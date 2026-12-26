"""Produce the exact-area compact comparison tables from the independent row data."""

from collections import defaultdict
import json
from pathlib import Path


data = json.loads((Path(__file__).parent.parent / "all-diagrams" /
                   "rows18-reference.json").read_text())


def transpose(rows):
    return [sum(row > col for row in rows) for col in range(rows[0])]


def empty_orbit(signature):
    return next(sizes for sizes in signature if 0 in sizes)


for area in (17, 18):
    with_pairs = area == 17
    import_name = "EmptyPairs" if with_pairs else "CompactRows"
    theorem = "exact_bucket_pairs_sound" if with_pairs else "exact_bucket_sound"
    checks = "preflight {bucket} || distinguishes emptyRows {bucket} || distinguishes emptyOnes {bucket}"
    if with_pairs:
        checks += " || distinguishes emptyPairs {bucket}"
    buckets = defaultdict(list)
    for rows, signature in data:
        if sum(rows) != area or rows[0] > len(rows):
            continue
        key = (sum(map(len, signature)),
               sum(sizes.count(2) for sizes in signature),
               sum(sizes.count(3) for sizes in signature))
        buckets[key].append((rows, signature))
    groups = sorted(buckets.items())
    out = [f"import {import_name}", f"namespace AllDiagrams.Compact{area}",
           "set_option maxRecDepth 10000",
           "set_option maxHeartbeats 5000000"]
    for i, (key, items) in enumerate(groups):
        ws = [rows for rows, _ in items]
        out.append(f"def b{i} : Bucket := ({list(key)}, {ws})")
        out.append(f"private theorem hs{i} : b{i}.2.all (fun w => decide (shortKey w = b{i}.1)) = true := by decide +kernel")
        if len(ws) == 1 or (len(ws) == 2 and transpose(ws[0]) == ws[1]):
            test = "preflight"
            proof = f"simp only [hc{i}, Bool.true_or]"
        elif len({len(empty_orbit(s)) for _, s in items}) == len(ws):
            test = "distinguishes emptyRows"
            proof = f"simp only [hc{i}, Bool.or_true, Bool.true_or]"
        elif len({empty_orbit(s).count(1) for _, s in items}) == len(ws):
            test = "distinguishes emptyOnes"
            proof = f"simp only [hc{i}, Bool.or_true, Bool.true_or]" if with_pairs else f"rw [hc{i}, Bool.or_true]"
        else:
            assert with_pairs and len({empty_orbit(s).count(2) for _, s in items}) == len(ws)
            test = "distinguishes emptyPairs"
            proof = f"rw [hc{i}, Bool.or_true]"
        out.append(f"private theorem hc{i} : {test} b{i} = true := by decide +kernel")
        check = checks.format(bucket=f"b{i}")
        out.append(f"private theorem pass{i} : ({check}) = true := by {proof}")
    names = ", ".join(f"b{i}" for i in range(len(groups)))
    tests = ", ".join(f"pass{i}" for i in range(len(groups)))
    keys = ", ".join(f"hs{i}" for i in range(len(groups)))
    out += [
        f"def table : List Bucket := [{names}]",
        f"private theorem cover : (table.flatMap Prod.snd).mergeSort = (narrowRows {area}).mergeSort := by\n  rw [List.mergeSort_eq_insertionSort, List.mergeSort_eq_insertionSort]\n  decide +kernel",
        "private theorem sorted : (table.map Prod.fst).IsChain (· < ·) := by decide +kernel",
        f'private theorem ok : table.all (fun g => {checks.format(bucket="g")}) = true := by',
        f"  simp only [table, List.all_cons, List.all_nil, Bool.true_and, {tests}]",
        "private theorem histograms : table.all (fun g => g.2.all (fun w => decide (shortKey w = g.1))) = true := by",
        f"  simp only [table, List.all_cons, List.all_nil, Bool.true_and, {keys}]",
        f"""theorem no_collision {{D E : YoungDiagram}} (hd : D.card = {area}) (he : E.card = {area})
    (hb : leeBag D = leeBag E) : D = E ∨ D = E.transpose :=
  compare_at_area {area} (fun D E => {theorem} {area} table (narrow_covers_from_rows cover)
    (keys_sorted sorted) (fun g hg w hw =>
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp histograms g hg) w hw))
    (fun g hg => List.all_eq_true.mp ok g hg) (D := D) (E := E)) hd he hb""",
        f"end AllDiagrams.Compact{area}",
        f"#print axioms AllDiagrams.Compact{area}.no_collision",
    ]
    (Path(__file__).parent / f"Compact{area}.lean").write_text("\n\n".join(out) + "\n")
    print(area, sum(map(len, buckets.values())), len(groups))
