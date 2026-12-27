import PeriodPrefix

namespace AllDiagrams.NumericCompact30

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1856 : Bucket := ([1650, 234, 632], [[6, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1856 : b1856.2.all (fun w => decide (numericShortKey w = b1856.1)) = true := by decide +kernel

private theorem pass1856 : (mixedCheck b1856 || distinguishes numericPairs b1856) = true := by
  rw [show mixedCheck b1856 = true from (numericMixedCheck_eq b1856).symm.trans (by decide +kernel : numericMixedCheck b1856 = true), Bool.true_or]

def b1857 : Bucket := ([1650, 242, 664], [[8, 8, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs1857 : b1857.2.all (fun w => decide (numericShortKey w = b1857.1)) = true := by decide +kernel

private theorem pass1857 : (mixedCheck b1857 || distinguishes numericPairs b1857) = true := by
  rw [show mixedCheck b1857 = true from (numericMixedCheck_eq b1857).symm.trans (by decide +kernel : numericMixedCheck b1857 = true), Bool.true_or]

def b1858 : Bucket := ([1651, 255, 735], [[10, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1858 : b1858.2.all (fun w => decide (numericShortKey w = b1858.1)) = true := by decide +kernel

private theorem pass1858 : (mixedCheck b1858 || distinguishes numericPairs b1858) = true := by
  rw [show mixedCheck b1858 = true from (numericMixedCheck_eq b1858).symm.trans (by decide +kernel : numericMixedCheck b1858 = true), Bool.true_or]

def b1859 : Bucket := ([1652, 239, 656], [[7, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1859 : b1859.2.all (fun w => decide (numericShortKey w = b1859.1)) = true := by decide +kernel

private theorem pass1859 : (mixedCheck b1859 || distinguishes numericPairs b1859) = true := by
  rw [show mixedCheck b1859 = true from (numericMixedCheck_eq b1859).symm.trans (by decide +kernel : numericMixedCheck b1859 = true), Bool.true_or]

def b1860 : Bucket := ([1652, 256, 735], [[11, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1], [11, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1860 : b1860.2.all (fun w => decide (numericShortKey w = b1860.1)) = true := by decide +kernel

private theorem pass1860 : (mixedCheck b1860 || distinguishes numericPairs b1860) = true := by
  rw [show mixedCheck b1860 = true from (numericMixedCheck_eq b1860).symm.trans (by decide +kernel : numericMixedCheck b1860 = true), Bool.true_or]

def b1861 : Bucket := ([1653, 230, 604], [[6, 6, 5, 4, 2, 2, 2, 2, 1]])

private theorem hs1861 : b1861.2.all (fun w => decide (numericShortKey w = b1861.1)) = true := by decide +kernel

private theorem pass1861 : (mixedCheck b1861 || distinguishes numericPairs b1861) = true := by
  rw [show mixedCheck b1861 = true from (numericMixedCheck_eq b1861).symm.trans (by decide +kernel : numericMixedCheck b1861 = true), Bool.true_or]

def b1862 : Bucket := ([1653, 245, 655], [[7, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1862 : b1862.2.all (fun w => decide (numericShortKey w = b1862.1)) = true := by decide +kernel

private theorem pass1862 : (mixedCheck b1862 || distinguishes numericPairs b1862) = true := by
  rw [show mixedCheck b1862 = true from (numericMixedCheck_eq b1862).symm.trans (by decide +kernel : numericMixedCheck b1862 = true), Bool.true_or]

def b1863 : Bucket := ([1653, 258, 740], [[11, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1863 : b1863.2.all (fun w => decide (numericShortKey w = b1863.1)) = true := by decide +kernel

private theorem pass1863 : (mixedCheck b1863 || distinguishes numericPairs b1863) = true := by
  rw [show mixedCheck b1863 = true from (numericMixedCheck_eq b1863).symm.trans (by decide +kernel : numericMixedCheck b1863 = true), Bool.true_or]

def b1864 : Bucket := ([1654, 243, 664], [[6, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1864 : b1864.2.all (fun w => decide (numericShortKey w = b1864.1)) = true := by decide +kernel

private theorem pass1864 : (mixedCheck b1864 || distinguishes numericPairs b1864) = true := by
  rw [show mixedCheck b1864 = true from (numericMixedCheck_eq b1864).symm.trans (by decide +kernel : numericMixedCheck b1864 = true), Bool.true_or]

def b1865 : Bucket := ([1654, 250, 688], [[9, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1865 : b1865.2.all (fun w => decide (numericShortKey w = b1865.1)) = true := by decide +kernel

private theorem pass1865 : (mixedCheck b1865 || distinguishes numericPairs b1865) = true := by
  rw [show mixedCheck b1865 = true from (numericMixedCheck_eq b1865).symm.trans (by decide +kernel : numericMixedCheck b1865 = true), Bool.true_or]

def b1866 : Bucket := ([1655, 237, 640], [[6, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1866 : b1866.2.all (fun w => decide (numericShortKey w = b1866.1)) = true := by decide +kernel

private theorem pass1866 : (mixedCheck b1866 || distinguishes numericPairs b1866) = true := by
  rw [show mixedCheck b1866 = true from (numericMixedCheck_eq b1866).symm.trans (by decide +kernel : numericMixedCheck b1866 = true), Bool.true_or]

def b1867 : Bucket := ([1655, 238, 639], [[6, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1867 : b1867.2.all (fun w => decide (numericShortKey w = b1867.1)) = true := by decide +kernel

private theorem pass1867 : (mixedCheck b1867 || distinguishes numericPairs b1867) = true := by
  rw [show mixedCheck b1867 = true from (numericMixedCheck_eq b1867).symm.trans (by decide +kernel : numericMixedCheck b1867 = true), Bool.true_or]

def b1868 : Bucket := ([1655, 242, 642], [[7, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1868 : b1868.2.all (fun w => decide (numericShortKey w = b1868.1)) = true := by decide +kernel

private theorem pass1868 : (mixedCheck b1868 || distinguishes numericPairs b1868) = true := by
  rw [show mixedCheck b1868 = true from (numericMixedCheck_eq b1868).symm.trans (by decide +kernel : numericMixedCheck b1868 = true), Bool.true_or]

def b1869 : Bucket := ([1656, 223, 574], [[7, 6, 6, 4, 3, 2, 2], [7, 7, 5, 4, 3, 3, 1]])

private theorem hs1869 : b1869.2.all (fun w => decide (numericShortKey w = b1869.1)) = true := by decide +kernel

private theorem pass1869 : (mixedCheck b1869 || distinguishes numericPairs b1869) = true := by
  rw [show mixedCheck b1869 = true from (numericMixedCheck_eq b1869).symm.trans (by decide +kernel : numericMixedCheck b1869 = true), Bool.true_or]

def b1870 : Bucket := ([1658, 246, 682], [[8, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1870 : b1870.2.all (fun w => decide (numericShortKey w = b1870.1)) = true := by decide +kernel

private theorem pass1870 : (mixedCheck b1870 || distinguishes numericPairs b1870) = true := by
  rw [show mixedCheck b1870 = true from (numericMixedCheck_eq b1870).symm.trans (by decide +kernel : numericMixedCheck b1870 = true), Bool.true_or]

def b1871 : Bucket := ([1659, 219, 574], [[7, 5, 5, 5, 4, 2, 1, 1]])

private theorem hs1871 : b1871.2.all (fun w => decide (numericShortKey w = b1871.1)) = true := by decide +kernel

private theorem pass1871 : (mixedCheck b1871 || distinguishes numericPairs b1871) = true := by
  rw [show mixedCheck b1871 = true from (numericMixedCheck_eq b1871).symm.trans (by decide +kernel : numericMixedCheck b1871 = true), Bool.true_or]

def b1872 : Bucket := ([1659, 225, 595], [[7, 7, 5, 4, 4, 1, 1, 1]])

private theorem hs1872 : b1872.2.all (fun w => decide (numericShortKey w = b1872.1)) = true := by decide +kernel

private theorem pass1872 : (mixedCheck b1872 || distinguishes numericPairs b1872) = true := by
  rw [show mixedCheck b1872 = true from (numericMixedCheck_eq b1872).symm.trans (by decide +kernel : numericMixedCheck b1872 = true), Bool.true_or]

def b1873 : Bucket := ([1662, 240, 666], [[7, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1873 : b1873.2.all (fun w => decide (numericShortKey w = b1873.1)) = true := by decide +kernel

private theorem pass1873 : (mixedCheck b1873 || distinguishes numericPairs b1873) = true := by
  rw [show mixedCheck b1873 = true from (numericMixedCheck_eq b1873).symm.trans (by decide +kernel : numericMixedCheck b1873 = true), Bool.true_or]

def b1874 : Bucket := ([1663, 232, 635], [[8, 4, 3, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs1874 : b1874.2.all (fun w => decide (numericShortKey w = b1874.1)) = true := by decide +kernel

private theorem pass1874 : (mixedCheck b1874 || distinguishes numericPairs b1874) = true := by
  rw [show mixedCheck b1874 = true from (numericMixedCheck_eq b1874).symm.trans (by decide +kernel : numericMixedCheck b1874 = true), Bool.true_or]

def b1875 : Bucket := ([1663, 246, 676], [[7, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1875 : b1875.2.all (fun w => decide (numericShortKey w = b1875.1)) = true := by decide +kernel

private theorem pass1875 : (mixedCheck b1875 || distinguishes numericPairs b1875) = true := by
  rw [show mixedCheck b1875 = true from (numericMixedCheck_eq b1875).symm.trans (by decide +kernel : numericMixedCheck b1875 = true), Bool.true_or]

def b1876 : Bucket := ([1663, 258, 744], [[11, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1876 : b1876.2.all (fun w => decide (numericShortKey w = b1876.1)) = true := by decide +kernel

private theorem pass1876 : (mixedCheck b1876 || distinguishes numericPairs b1876) = true := by
  rw [show mixedCheck b1876 = true from (numericMixedCheck_eq b1876).symm.trans (by decide +kernel : numericMixedCheck b1876 = true), Bool.true_or]

def b1877 : Bucket := ([1665, 220, 575], [[6, 5, 4, 4, 4, 3, 2, 1, 1]])

private theorem hs1877 : b1877.2.all (fun w => decide (numericShortKey w = b1877.1)) = true := by decide +kernel

private theorem pass1877 : (mixedCheck b1877 || distinguishes numericPairs b1877) = true := by
  rw [show mixedCheck b1877 = true from (numericMixedCheck_eq b1877).symm.trans (by decide +kernel : numericMixedCheck b1877 = true), Bool.true_or]

def b1878 : Bucket := ([1665, 225, 588], [[6, 5, 5, 3, 3, 3, 2, 2, 1]])

private theorem hs1878 : b1878.2.all (fun w => decide (numericShortKey w = b1878.1)) = true := by decide +kernel

private theorem pass1878 : (mixedCheck b1878 || distinguishes numericPairs b1878) = true := by
  rw [show mixedCheck b1878 = true from (numericMixedCheck_eq b1878).symm.trans (by decide +kernel : numericMixedCheck b1878 = true), Bool.true_or]

def b1879 : Bucket := ([1665, 227, 597], [[6, 6, 6, 4, 3, 2, 1, 1, 1]])

private theorem hs1879 : b1879.2.all (fun w => decide (numericShortKey w = b1879.1)) = true := by decide +kernel

private theorem pass1879 : (mixedCheck b1879 || distinguishes numericPairs b1879) = true := by
  rw [show mixedCheck b1879 = true from (numericMixedCheck_eq b1879).symm.trans (by decide +kernel : numericMixedCheck b1879 = true), Bool.true_or]

def b1880 : Bucket := ([1665, 248, 685], [[8, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1880 : b1880.2.all (fun w => decide (numericShortKey w = b1880.1)) = true := by decide +kernel

private theorem pass1880 : (mixedCheck b1880 || distinguishes numericPairs b1880) = true := by
  rw [show mixedCheck b1880 = true from (numericMixedCheck_eq b1880).symm.trans (by decide +kernel : numericMixedCheck b1880 = true), Bool.true_or]

def b1881 : Bucket := ([1667, 223, 579], [[6, 5, 5, 5, 3, 2, 2, 1, 1]])

private theorem hs1881 : b1881.2.all (fun w => decide (numericShortKey w = b1881.1)) = true := by decide +kernel

private theorem pass1881 : (mixedCheck b1881 || distinguishes numericPairs b1881) = true := by
  rw [show mixedCheck b1881 = true from (numericMixedCheck_eq b1881).symm.trans (by decide +kernel : numericMixedCheck b1881 = true), Bool.true_or]

def b1882 : Bucket := ([1667, 225, 593], [[6, 6, 5, 5, 3, 2, 1, 1, 1]])

private theorem hs1882 : b1882.2.all (fun w => decide (numericShortKey w = b1882.1)) = true := by decide +kernel

private theorem pass1882 : (mixedCheck b1882 || distinguishes numericPairs b1882) = true := by
  rw [show mixedCheck b1882 = true from (numericMixedCheck_eq b1882).symm.trans (by decide +kernel : numericMixedCheck b1882 = true), Bool.true_or]

def b1883 : Bucket := ([1667, 241, 657], [[6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1883 : b1883.2.all (fun w => decide (numericShortKey w = b1883.1)) = true := by decide +kernel

private theorem pass1883 : (mixedCheck b1883 || distinguishes numericPairs b1883) = true := by
  rw [show mixedCheck b1883 = true from (numericMixedCheck_eq b1883).symm.trans (by decide +kernel : numericMixedCheck b1883 = true), Bool.true_or]

def b1884 : Bucket := ([1669, 230, 601], [[6, 5, 5, 3, 2, 2, 2, 2, 2, 1]])

private theorem hs1884 : b1884.2.all (fun w => decide (numericShortKey w = b1884.1)) = true := by decide +kernel

private theorem pass1884 : (mixedCheck b1884 || distinguishes numericPairs b1884) = true := by
  rw [show mixedCheck b1884 = true from (numericMixedCheck_eq b1884).symm.trans (by decide +kernel : numericMixedCheck b1884 = true), Bool.true_or]

def b1885 : Bucket := ([1670, 231, 622], [[7, 7, 4, 4, 4, 1, 1, 1, 1]])

private theorem hs1885 : b1885.2.all (fun w => decide (numericShortKey w = b1885.1)) = true := by decide +kernel

private theorem pass1885 : (mixedCheck b1885 || distinguishes numericPairs b1885) = true := by
  rw [show mixedCheck b1885 = true from (numericMixedCheck_eq b1885).symm.trans (by decide +kernel : numericMixedCheck b1885 = true), Bool.true_or]

def b1886 : Bucket := ([1670, 238, 648], [[9, 4, 3, 3, 3, 2, 2, 2, 2], [9, 9, 5, 2, 1, 1, 1, 1, 1]])

private theorem hs1886 : b1886.2.all (fun w => decide (numericShortKey w = b1886.1)) = true := by decide +kernel

private theorem pass1886 : (mixedCheck b1886 || distinguishes numericPairs b1886) = true := by
  rw [show mixedCheck b1886 = true from (numericMixedCheck_eq b1886).symm.trans (by decide +kernel : numericMixedCheck b1886 = true), Bool.true_or]

def b1887 : Bucket := ([1670, 247, 681], [[8, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1887 : b1887.2.all (fun w => decide (numericShortKey w = b1887.1)) = true := by decide +kernel

private theorem pass1887 : (mixedCheck b1887 || distinguishes numericPairs b1887) = true := by
  rw [show mixedCheck b1887 = true from (numericMixedCheck_eq b1887).symm.trans (by decide +kernel : numericMixedCheck b1887 = true), Bool.true_or]

def b1888 : Bucket := ([1671, 227, 612], [[7, 4, 4, 4, 3, 3, 2, 2, 1]])

private theorem hs1888 : b1888.2.all (fun w => decide (numericShortKey w = b1888.1)) = true := by decide +kernel

private theorem pass1888 : (mixedCheck b1888 || distinguishes numericPairs b1888) = true := by
  rw [show mixedCheck b1888 = true from (numericMixedCheck_eq b1888).symm.trans (by decide +kernel : numericMixedCheck b1888 = true), Bool.true_or]

def b1889 : Bucket := ([1671, 255, 735], [[10, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1889 : b1889.2.all (fun w => decide (numericShortKey w = b1889.1)) = true := by decide +kernel

private theorem pass1889 : (mixedCheck b1889 || distinguishes numericPairs b1889) = true := by
  rw [show mixedCheck b1889 = true from (numericMixedCheck_eq b1889).symm.trans (by decide +kernel : numericMixedCheck b1889 = true), Bool.true_or]

def b1890 : Bucket := ([1672, 229, 617], [[6, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1890 : b1890.2.all (fun w => decide (numericShortKey w = b1890.1)) = true := by decide +kernel

private theorem pass1890 : (mixedCheck b1890 || distinguishes numericPairs b1890) = true := by
  rw [show mixedCheck b1890 = true from (numericMixedCheck_eq b1890).symm.trans (by decide +kernel : numericMixedCheck b1890 = true), Bool.true_or]

def b1891 : Bucket := ([1672, 250, 676], [[9, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1891 : b1891.2.all (fun w => decide (numericShortKey w = b1891.1)) = true := by decide +kernel

private theorem pass1891 : (mixedCheck b1891 || distinguishes numericPairs b1891) = true := by
  rw [show mixedCheck b1891 = true from (numericMixedCheck_eq b1891).symm.trans (by decide +kernel : numericMixedCheck b1891 = true), Bool.true_or]

def b1892 : Bucket := ([1673, 221, 580], [[7, 5, 5, 5, 3, 3, 1, 1]])

private theorem hs1892 : b1892.2.all (fun w => decide (numericShortKey w = b1892.1)) = true := by decide +kernel

private theorem pass1892 : (mixedCheck b1892 || distinguishes numericPairs b1892) = true := by
  rw [show mixedCheck b1892 = true from (numericMixedCheck_eq b1892).symm.trans (by decide +kernel : numericMixedCheck b1892 = true), Bool.true_or]

def b1893 : Bucket := ([1673, 225, 598], [[7, 7, 5, 5, 3, 1, 1, 1]])

private theorem hs1893 : b1893.2.all (fun w => decide (numericShortKey w = b1893.1)) = true := by decide +kernel

private theorem pass1893 : (mixedCheck b1893 || distinguishes numericPairs b1893) = true := by
  rw [show mixedCheck b1893 = true from (numericMixedCheck_eq b1893).symm.trans (by decide +kernel : numericMixedCheck b1893 = true), Bool.true_or]

def b1894 : Bucket := ([1673, 232, 629], [[6, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1894 : b1894.2.all (fun w => decide (numericShortKey w = b1894.1)) = true := by decide +kernel

private theorem pass1894 : (mixedCheck b1894 || distinguishes numericPairs b1894) = true := by
  rw [show mixedCheck b1894 = true from (numericMixedCheck_eq b1894).symm.trans (by decide +kernel : numericMixedCheck b1894 = true), Bool.true_or]

def b1895 : Bucket := ([1674, 240, 651], [[6, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1895 : b1895.2.all (fun w => decide (numericShortKey w = b1895.1)) = true := by decide +kernel

private theorem pass1895 : (mixedCheck b1895 || distinguishes numericPairs b1895) = true := by
  rw [show mixedCheck b1895 = true from (numericMixedCheck_eq b1895).symm.trans (by decide +kernel : numericMixedCheck b1895 = true), Bool.true_or]

def b1896 : Bucket := ([1675, 232, 622], [[8, 7, 7, 2, 2, 1, 1, 1, 1]])

private theorem hs1896 : b1896.2.all (fun w => decide (numericShortKey w = b1896.1)) = true := by decide +kernel

private theorem pass1896 : (mixedCheck b1896 || distinguishes numericPairs b1896) = true := by
  rw [show mixedCheck b1896 = true from (numericMixedCheck_eq b1896).symm.trans (by decide +kernel : numericMixedCheck b1896 = true), Bool.true_or]

def b1897 : Bucket := ([1675, 239, 655], [[6, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1897 : b1897.2.all (fun w => decide (numericShortKey w = b1897.1)) = true := by decide +kernel

private theorem pass1897 : (mixedCheck b1897 || distinguishes numericPairs b1897) = true := by
  rw [show mixedCheck b1897 = true from (numericMixedCheck_eq b1897).symm.trans (by decide +kernel : numericMixedCheck b1897 = true), Bool.true_or]

def b1898 : Bucket := ([1675, 253, 708], [[9, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1898 : b1898.2.all (fun w => decide (numericShortKey w = b1898.1)) = true := by decide +kernel

private theorem pass1898 : (mixedCheck b1898 || distinguishes numericPairs b1898) = true := by
  rw [show mixedCheck b1898 = true from (numericMixedCheck_eq b1898).symm.trans (by decide +kernel : numericMixedCheck b1898 = true), Bool.true_or]

def b1899 : Bucket := ([1676, 225, 596], [[6, 6, 5, 4, 4, 2, 1, 1, 1]])

private theorem hs1899 : b1899.2.all (fun w => decide (numericShortKey w = b1899.1)) = true := by decide +kernel

private theorem pass1899 : (mixedCheck b1899 || distinguishes numericPairs b1899) = true := by
  rw [show mixedCheck b1899 = true from (numericMixedCheck_eq b1899).symm.trans (by decide +kernel : numericMixedCheck b1899 = true), Bool.true_or]

def b1900 : Bucket := ([1677, 237, 652], [[8, 6, 5, 5, 1, 1, 1, 1, 1, 1]])

private theorem hs1900 : b1900.2.all (fun w => decide (numericShortKey w = b1900.1)) = true := by decide +kernel

private theorem pass1900 : (mixedCheck b1900 || distinguishes numericPairs b1900) = true := by
  rw [show mixedCheck b1900 = true from (numericMixedCheck_eq b1900).symm.trans (by decide +kernel : numericMixedCheck b1900 = true), Bool.true_or]

def b1901 : Bucket := ([1680, 224, 589], [[7, 5, 4, 4, 4, 2, 2, 2]])

private theorem hs1901 : b1901.2.all (fun w => decide (numericShortKey w = b1901.1)) = true := by decide +kernel

private theorem pass1901 : (mixedCheck b1901 || distinguishes numericPairs b1901) = true := by
  rw [show mixedCheck b1901 = true from (numericMixedCheck_eq b1901).symm.trans (by decide +kernel : numericMixedCheck b1901 = true), Bool.true_or]

def b1902 : Bucket := ([1680, 229, 604], [[6, 5, 4, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs1902 : b1902.2.all (fun w => decide (numericShortKey w = b1902.1)) = true := by decide +kernel

private theorem pass1902 : (mixedCheck b1902 || distinguishes numericPairs b1902) = true := by
  rw [show mixedCheck b1902 = true from (numericMixedCheck_eq b1902).symm.trans (by decide +kernel : numericMixedCheck b1902 = true), Bool.true_or]

def b1903 : Bucket := ([1680, 233, 623], [[7, 6, 3, 3, 3, 2, 2, 2, 2]])

private theorem hs1903 : b1903.2.all (fun w => decide (numericShortKey w = b1903.1)) = true := by decide +kernel

private theorem pass1903 : (mixedCheck b1903 || distinguishes numericPairs b1903) = true := by
  rw [show mixedCheck b1903 = true from (numericMixedCheck_eq b1903).symm.trans (by decide +kernel : numericMixedCheck b1903 = true), Bool.true_or]

def b1904 : Bucket := ([1680, 243, 676], [[9, 4, 4, 2, 2, 2, 2, 2, 2, 1]])

private theorem hs1904 : b1904.2.all (fun w => decide (numericShortKey w = b1904.1)) = true := by decide +kernel

private theorem pass1904 : (mixedCheck b1904 || distinguishes numericPairs b1904) = true := by
  rw [show mixedCheck b1904 = true from (numericMixedCheck_eq b1904).symm.trans (by decide +kernel : numericMixedCheck b1904 = true), Bool.true_or]

def b1905 : Bucket := ([1682, 226, 600], [[6, 6, 4, 4, 4, 2, 2, 1, 1]])

private theorem hs1905 : b1905.2.all (fun w => decide (numericShortKey w = b1905.1)) = true := by decide +kernel

private theorem pass1905 : (mixedCheck b1905 || distinguishes numericPairs b1905) = true := by
  rw [show mixedCheck b1905 = true from (numericMixedCheck_eq b1905).symm.trans (by decide +kernel : numericMixedCheck b1905 = true), Bool.true_or]

def b1906 : Bucket := ([1682, 234, 640], [[6, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1906 : b1906.2.all (fun w => decide (numericShortKey w = b1906.1)) = true := by decide +kernel

private theorem pass1906 : (mixedCheck b1906 || distinguishes numericPairs b1906) = true := by
  rw [show mixedCheck b1906 = true from (numericMixedCheck_eq b1906).symm.trans (by decide +kernel : numericMixedCheck b1906 = true), Bool.true_or]

def b1907 : Bucket := ([1682, 245, 670], [[10, 4, 3, 2, 2, 2, 2, 2, 2, 1], [10, 9, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1907 : b1907.2.all (fun w => decide (numericShortKey w = b1907.1)) = true := by decide +kernel

private theorem pass1907 : (mixedCheck b1907 || distinguishes numericPairs b1907) = true := by
  rw [show mixedCheck b1907 = true from (numericMixedCheck_eq b1907).symm.trans (by decide +kernel : numericMixedCheck b1907 = true), Bool.true_or]

def b1908 : Bucket := ([1685, 237, 652], [[8, 8, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs1908 : b1908.2.all (fun w => decide (numericShortKey w = b1908.1)) = true := by decide +kernel

private theorem pass1908 : (mixedCheck b1908 || distinguishes numericPairs b1908) = true := by
  rw [show mixedCheck b1908 = true from (numericMixedCheck_eq b1908).symm.trans (by decide +kernel : numericMixedCheck b1908 = true), Bool.true_or]

def b1909 : Bucket := ([1686, 233, 621], [[6, 6, 6, 3, 3, 2, 1, 1, 1, 1]])

private theorem hs1909 : b1909.2.all (fun w => decide (numericShortKey w = b1909.1)) = true := by decide +kernel

private theorem pass1909 : (mixedCheck b1909 || distinguishes numericPairs b1909) = true := by
  rw [show mixedCheck b1909 = true from (numericMixedCheck_eq b1909).symm.trans (by decide +kernel : numericMixedCheck b1909 = true), Bool.true_or]

def b1910 : Bucket := ([1686, 234, 620], [[6, 6, 6, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs1910 : b1910.2.all (fun w => decide (numericShortKey w = b1910.1)) = true := by decide +kernel

private theorem pass1910 : (mixedCheck b1910 || distinguishes numericPairs b1910) = true := by
  rw [show mixedCheck b1910 = true from (numericMixedCheck_eq b1910).symm.trans (by decide +kernel : numericMixedCheck b1910 = true), Bool.true_or]

def b1911 : Bucket := ([1686, 255, 740], [[10, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1911 : b1911.2.all (fun w => decide (numericShortKey w = b1911.1)) = true := by decide +kernel

private theorem pass1911 : (mixedCheck b1911 || distinguishes numericPairs b1911) = true := by
  rw [show mixedCheck b1911 = true from (numericMixedCheck_eq b1911).symm.trans (by decide +kernel : numericMixedCheck b1911 = true), Bool.true_or]

def b1912 : Bucket := ([1687, 235, 633], [[7, 7, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs1912 : b1912.2.all (fun w => decide (numericShortKey w = b1912.1)) = true := by decide +kernel

private theorem pass1912 : (mixedCheck b1912 || distinguishes numericPairs b1912) = true := by
  rw [show mixedCheck b1912 = true from (numericMixedCheck_eq b1912).symm.trans (by decide +kernel : numericMixedCheck b1912 = true), Bool.true_or]

def b1913 : Bucket := ([1687, 237, 631], [[6, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1913 : b1913.2.all (fun w => decide (numericShortKey w = b1913.1)) = true := by decide +kernel

private theorem pass1913 : (mixedCheck b1913 || distinguishes numericPairs b1913) = true := by
  rw [show mixedCheck b1913 = true from (numericMixedCheck_eq b1913).symm.trans (by decide +kernel : numericMixedCheck b1913 = true), Bool.true_or]

def b1914 : Bucket := ([1688, 223, 580], [[7, 6, 5, 4, 3, 3, 2], [7, 7, 6, 4, 3, 2, 1]])

private theorem hs1914 : b1914.2.all (fun w => decide (numericShortKey w = b1914.1)) = true := by decide +kernel

private theorem pass1914 : (mixedCheck b1914 || distinguishes numericPairs b1914) = true := by
  rw [show mixedCheck b1914 = true from (numericMixedCheck_eq b1914).symm.trans (by decide +kernel : numericMixedCheck b1914 = true), Bool.true_or]

def b1915 : Bucket := ([1690, 239, 650], [[7, 7, 6, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1915 : b1915.2.all (fun w => decide (numericShortKey w = b1915.1)) = true := by decide +kernel

private theorem pass1915 : (mixedCheck b1915 || distinguishes numericPairs b1915) = true := by
  rw [show mixedCheck b1915 = true from (numericMixedCheck_eq b1915).symm.trans (by decide +kernel : numericMixedCheck b1915 = true), Bool.true_or]

def b1916 : Bucket := ([1690, 243, 661], [[9, 9, 4, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1916 : b1916.2.all (fun w => decide (numericShortKey w = b1916.1)) = true := by decide +kernel

private theorem pass1916 : (mixedCheck b1916 || distinguishes numericPairs b1916) = true := by
  rw [show mixedCheck b1916 = true from (numericMixedCheck_eq b1916).symm.trans (by decide +kernel : numericMixedCheck b1916 = true), Bool.true_or]

def b1917 : Bucket := ([1690, 245, 662], [[7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1917 : b1917.2.all (fun w => decide (numericShortKey w = b1917.1)) = true := by decide +kernel

private theorem pass1917 : (mixedCheck b1917 || distinguishes numericPairs b1917) = true := by
  rw [show mixedCheck b1917 = true from (numericMixedCheck_eq b1917).symm.trans (by decide +kernel : numericMixedCheck b1917 = true), Bool.true_or]

def b1918 : Bucket := ([1690, 252, 700], [[9, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1918 : b1918.2.all (fun w => decide (numericShortKey w = b1918.1)) = true := by decide +kernel

private theorem pass1918 : (mixedCheck b1918 || distinguishes numericPairs b1918) = true := by
  rw [show mixedCheck b1918 = true from (numericMixedCheck_eq b1918).symm.trans (by decide +kernel : numericMixedCheck b1918 = true), Bool.true_or]

def b1919 : Bucket := ([1691, 223, 586], [[6, 5, 5, 4, 4, 2, 2, 1, 1]])

private theorem hs1919 : b1919.2.all (fun w => decide (numericShortKey w = b1919.1)) = true := by decide +kernel

private theorem pass1919 : (mixedCheck b1919 || distinguishes numericPairs b1919) = true := by
  rw [show mixedCheck b1919 = true from (numericMixedCheck_eq b1919).symm.trans (by decide +kernel : numericMixedCheck b1919 = true), Bool.true_or]

def chunk29 : List Bucket := [b1856, b1857, b1858, b1859, b1860, b1861, b1862, b1863, b1864, b1865, b1866, b1867, b1868, b1869, b1870, b1871, b1872, b1873, b1874, b1875, b1876, b1877, b1878, b1879, b1880, b1881, b1882, b1883, b1884, b1885, b1886, b1887, b1888, b1889, b1890, b1891, b1892, b1893, b1894, b1895, b1896, b1897, b1898, b1899, b1900, b1901, b1902, b1903, b1904, b1905, b1906, b1907, b1908, b1909, b1910, b1911, b1912, b1913, b1914, b1915, b1916, b1917, b1918, b1919]

theorem chunk29_checks : chunk29.all (fun g => mixedCheck g || distinguishes numericPairs g) = true := by
  simp only [chunk29, List.all_cons, List.all_nil, Bool.true_and, pass1856, pass1857, pass1858, pass1859, pass1860, pass1861, pass1862, pass1863, pass1864, pass1865, pass1866, pass1867, pass1868, pass1869, pass1870, pass1871, pass1872, pass1873, pass1874, pass1875, pass1876, pass1877, pass1878, pass1879, pass1880, pass1881, pass1882, pass1883, pass1884, pass1885, pass1886, pass1887, pass1888, pass1889, pass1890, pass1891, pass1892, pass1893, pass1894, pass1895, pass1896, pass1897, pass1898, pass1899, pass1900, pass1901, pass1902, pass1903, pass1904, pass1905, pass1906, pass1907, pass1908, pass1909, pass1910, pass1911, pass1912, pass1913, pass1914, pass1915, pass1916, pass1917, pass1918, pass1919]

theorem chunk29_keys : chunk29.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk29, List.all_cons, List.all_nil, Bool.true_and, hs1856, hs1857, hs1858, hs1859, hs1860, hs1861, hs1862, hs1863, hs1864, hs1865, hs1866, hs1867, hs1868, hs1869, hs1870, hs1871, hs1872, hs1873, hs1874, hs1875, hs1876, hs1877, hs1878, hs1879, hs1880, hs1881, hs1882, hs1883, hs1884, hs1885, hs1886, hs1887, hs1888, hs1889, hs1890, hs1891, hs1892, hs1893, hs1894, hs1895, hs1896, hs1897, hs1898, hs1899, hs1900, hs1901, hs1902, hs1903, hs1904, hs1905, hs1906, hs1907, hs1908, hs1909, hs1910, hs1911, hs1912, hs1913, hs1914, hs1915, hs1916, hs1917, hs1918, hs1919]

end AllDiagrams.NumericCompact30
