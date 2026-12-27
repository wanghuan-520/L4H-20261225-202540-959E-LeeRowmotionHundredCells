import SingletonReturn

namespace AllDiagrams.NumericCompact29

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def b1984 : Bucket := ([1713, 234, 664], [[8, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1984 : b1984.2.all (fun w => decide (numericShortKey w = b1984.1)) = true := by decide +kernel

private theorem baseline1984 : (mixedCheck b1984 || distinguishes numericPairs b1984) = true := by
  rw [show mixedCheck b1984 = true from (numericMixedCheck_eq b1984).symm.trans (by decide +kernel : numericMixedCheck b1984 = true), Bool.true_or]

private theorem pass1984 : (mixedCheck b1984 || distinguishes numericPairs b1984 || distinguishes (singletonReturnKey 10) b1984) = true := by
  rw [baseline1984, Bool.true_or]

def b1985 : Bucket := ([1714, 232, 647], [[7, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1985 : b1985.2.all (fun w => decide (numericShortKey w = b1985.1)) = true := by decide +kernel

private theorem baseline1985 : (mixedCheck b1985 || distinguishes numericPairs b1985) = true := by
  rw [show mixedCheck b1985 = true from (numericMixedCheck_eq b1985).symm.trans (by decide +kernel : numericMixedCheck b1985 = true), Bool.true_or]

private theorem pass1985 : (mixedCheck b1985 || distinguishes numericPairs b1985 || distinguishes (singletonReturnKey 10) b1985) = true := by
  rw [baseline1985, Bool.true_or]

def b1986 : Bucket := ([1716, 238, 678], [[10, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1986 : b1986.2.all (fun w => decide (numericShortKey w = b1986.1)) = true := by decide +kernel

private theorem baseline1986 : (mixedCheck b1986 || distinguishes numericPairs b1986) = true := by
  rw [show mixedCheck b1986 = true from (numericMixedCheck_eq b1986).symm.trans (by decide +kernel : numericMixedCheck b1986 = true), Bool.true_or]

private theorem pass1986 : (mixedCheck b1986 || distinguishes numericPairs b1986 || distinguishes (singletonReturnKey 10) b1986) = true := by
  rw [baseline1986, Bool.true_or]

def b1987 : Bucket := ([1718, 222, 605], [[6, 6, 4, 3, 3, 2, 2, 1, 1, 1]])

private theorem hs1987 : b1987.2.all (fun w => decide (numericShortKey w = b1987.1)) = true := by decide +kernel

private theorem baseline1987 : (mixedCheck b1987 || distinguishes numericPairs b1987) = true := by
  rw [show mixedCheck b1987 = true from (numericMixedCheck_eq b1987).symm.trans (by decide +kernel : numericMixedCheck b1987 = true), Bool.true_or]

private theorem pass1987 : (mixedCheck b1987 || distinguishes numericPairs b1987 || distinguishes (singletonReturnKey 10) b1987) = true := by
  rw [baseline1987, Bool.true_or]

def b1988 : Bucket := ([1718, 226, 620], [[6, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1]])

private theorem hs1988 : b1988.2.all (fun w => decide (numericShortKey w = b1988.1)) = true := by decide +kernel

private theorem baseline1988 : (mixedCheck b1988 || distinguishes numericPairs b1988) = true := by
  rw [show mixedCheck b1988 = true from (numericMixedCheck_eq b1988).symm.trans (by decide +kernel : numericMixedCheck b1988 = true), Bool.true_or]

private theorem pass1988 : (mixedCheck b1988 || distinguishes numericPairs b1988 || distinguishes (singletonReturnKey 10) b1988) = true := by
  rw [baseline1988, Bool.true_or]

def b1989 : Bucket := ([1718, 226, 626], [[7, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs1989 : b1989.2.all (fun w => decide (numericShortKey w = b1989.1)) = true := by decide +kernel

private theorem baseline1989 : (mixedCheck b1989 || distinguishes numericPairs b1989) = true := by
  rw [show mixedCheck b1989 = true from (numericMixedCheck_eq b1989).symm.trans (by decide +kernel : numericMixedCheck b1989 = true), Bool.true_or]

private theorem pass1989 : (mixedCheck b1989 || distinguishes numericPairs b1989 || distinguishes (singletonReturnKey 10) b1989) = true := by
  rw [baseline1989, Bool.true_or]

def b1990 : Bucket := ([1718, 230, 638], [[7, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs1990 : b1990.2.all (fun w => decide (numericShortKey w = b1990.1)) = true := by decide +kernel

private theorem baseline1990 : (mixedCheck b1990 || distinguishes numericPairs b1990) = true := by
  rw [show mixedCheck b1990 = true from (numericMixedCheck_eq b1990).symm.trans (by decide +kernel : numericMixedCheck b1990 = true), Bool.true_or]

private theorem pass1990 : (mixedCheck b1990 || distinguishes numericPairs b1990 || distinguishes (singletonReturnKey 10) b1990) = true := by
  rw [baseline1990, Bool.true_or]

def b1991 : Bucket := ([1719, 215, 576], [[7, 5, 5, 4, 3, 2, 2, 1]])

private theorem hs1991 : b1991.2.all (fun w => decide (numericShortKey w = b1991.1)) = true := by decide +kernel

private theorem baseline1991 : (mixedCheck b1991 || distinguishes numericPairs b1991) = true := by
  rw [show mixedCheck b1991 = true from (numericMixedCheck_eq b1991).symm.trans (by decide +kernel : numericMixedCheck b1991 = true), Bool.true_or]

private theorem pass1991 : (mixedCheck b1991 || distinguishes numericPairs b1991 || distinguishes (singletonReturnKey 10) b1991) = true := by
  rw [baseline1991, Bool.true_or]

def b1992 : Bucket := ([1719, 222, 605], [[6, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs1992 : b1992.2.all (fun w => decide (numericShortKey w = b1992.1)) = true := by decide +kernel

private theorem baseline1992 : (mixedCheck b1992 || distinguishes numericPairs b1992) = true := by
  rw [show mixedCheck b1992 = true from (numericMixedCheck_eq b1992).symm.trans (by decide +kernel : numericMixedCheck b1992 = true), Bool.true_or]

private theorem pass1992 : (mixedCheck b1992 || distinguishes numericPairs b1992 || distinguishes (singletonReturnKey 10) b1992) = true := by
  rw [baseline1992, Bool.true_or]

def b1993 : Bucket := ([1720, 234, 664], [[8, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1993 : b1993.2.all (fun w => decide (numericShortKey w = b1993.1)) = true := by decide +kernel

private theorem baseline1993 : (mixedCheck b1993 || distinguishes numericPairs b1993) = true := by
  rw [show mixedCheck b1993 = true from (numericMixedCheck_eq b1993).symm.trans (by decide +kernel : numericMixedCheck b1993 = true), Bool.true_or]

private theorem pass1993 : (mixedCheck b1993 || distinguishes numericPairs b1993 || distinguishes (singletonReturnKey 10) b1993) = true := by
  rw [baseline1993, Bool.true_or]

def b1994 : Bucket := ([1722, 236, 662], [[9, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1994 : b1994.2.all (fun w => decide (numericShortKey w = b1994.1)) = true := by decide +kernel

private theorem baseline1994 : (mixedCheck b1994 || distinguishes numericPairs b1994) = true := by
  rw [show mixedCheck b1994 = true from (numericMixedCheck_eq b1994).symm.trans (by decide +kernel : numericMixedCheck b1994 = true), Bool.true_or]

private theorem pass1994 : (mixedCheck b1994 || distinguishes numericPairs b1994 || distinguishes (singletonReturnKey 10) b1994) = true := by
  rw [baseline1994, Bool.true_or]

def b1995 : Bucket := ([1723, 225, 626], [[8, 6, 3, 3, 3, 3, 1, 1, 1]])

private theorem hs1995 : b1995.2.all (fun w => decide (numericShortKey w = b1995.1)) = true := by decide +kernel

private theorem baseline1995 : (mixedCheck b1995 || distinguishes numericPairs b1995) = true := by
  rw [show mixedCheck b1995 = true from (numericMixedCheck_eq b1995).symm.trans (by decide +kernel : numericMixedCheck b1995 = true), Bool.true_or]

private theorem pass1995 : (mixedCheck b1995 || distinguishes numericPairs b1995 || distinguishes (singletonReturnKey 10) b1995) = true := by
  rw [baseline1995, Bool.true_or]

def b1996 : Bucket := ([1723, 226, 623], [[7, 6, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs1996 : b1996.2.all (fun w => decide (numericShortKey w = b1996.1)) = true := by decide +kernel

private theorem baseline1996 : (mixedCheck b1996 || distinguishes numericPairs b1996) = true := by
  rw [show mixedCheck b1996 = true from (numericMixedCheck_eq b1996).symm.trans (by decide +kernel : numericMixedCheck b1996 = true), Bool.true_or]

private theorem pass1996 : (mixedCheck b1996 || distinguishes numericPairs b1996 || distinguishes (singletonReturnKey 10) b1996) = true := by
  rw [baseline1996, Bool.true_or]

def b1997 : Bucket := ([1724, 229, 630], [[7, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs1997 : b1997.2.all (fun w => decide (numericShortKey w = b1997.1)) = true := by decide +kernel

private theorem baseline1997 : (mixedCheck b1997 || distinguishes numericPairs b1997) = true := by
  rw [show mixedCheck b1997 = true from (numericMixedCheck_eq b1997).symm.trans (by decide +kernel : numericMixedCheck b1997 = true), Bool.true_or]

private theorem pass1997 : (mixedCheck b1997 || distinguishes numericPairs b1997 || distinguishes (singletonReturnKey 10) b1997) = true := by
  rw [baseline1997, Bool.true_or]

def b1998 : Bucket := ([1725, 225, 615], [[6, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs1998 : b1998.2.all (fun w => decide (numericShortKey w = b1998.1)) = true := by decide +kernel

private theorem baseline1998 : (mixedCheck b1998 || distinguishes numericPairs b1998) = true := by
  rw [show mixedCheck b1998 = true from (numericMixedCheck_eq b1998).symm.trans (by decide +kernel : numericMixedCheck b1998 = true), Bool.true_or]

private theorem pass1998 : (mixedCheck b1998 || distinguishes numericPairs b1998 || distinguishes (singletonReturnKey 10) b1998) = true := by
  rw [baseline1998, Bool.true_or]

def b1999 : Bucket := ([1725, 228, 646], [[8, 4, 4, 4, 2, 2, 2, 1, 1, 1]])

private theorem hs1999 : b1999.2.all (fun w => decide (numericShortKey w = b1999.1)) = true := by decide +kernel

private theorem baseline1999 : (mixedCheck b1999 || distinguishes numericPairs b1999) = true := by
  rw [show mixedCheck b1999 = true from (numericMixedCheck_eq b1999).symm.trans (by decide +kernel : numericMixedCheck b1999 = true), Bool.true_or]

private theorem pass1999 : (mixedCheck b1999 || distinguishes numericPairs b1999 || distinguishes (singletonReturnKey 10) b1999) = true := by
  rw [baseline1999, Bool.true_or]

def b2000 : Bucket := ([1725, 230, 639], [[8, 6, 3, 2, 2, 2, 2, 2, 1, 1]])

private theorem hs2000 : b2000.2.all (fun w => decide (numericShortKey w = b2000.1)) = true := by decide +kernel

private theorem baseline2000 : (mixedCheck b2000 || distinguishes numericPairs b2000) = true := by
  rw [show mixedCheck b2000 = true from (numericMixedCheck_eq b2000).symm.trans (by decide +kernel : numericMixedCheck b2000 = true), Bool.true_or]

private theorem pass2000 : (mixedCheck b2000 || distinguishes numericPairs b2000 || distinguishes (singletonReturnKey 10) b2000) = true := by
  rw [baseline2000, Bool.true_or]

def b2001 : Bucket := ([1726, 231, 640], [[9, 6, 3, 2, 2, 2, 2, 2, 1], [9, 8, 3, 2, 2, 2, 1, 1, 1]])

private theorem hs2001 : b2001.2.all (fun w => decide (numericShortKey w = b2001.1)) = true := by decide +kernel

private theorem baseline2001 : (mixedCheck b2001 || distinguishes numericPairs b2001) = true := by
  rw [show mixedCheck b2001 = true from (numericMixedCheck_eq b2001).symm.trans (by decide +kernel : numericMixedCheck b2001 = true), Bool.true_or]

private theorem pass2001 : (mixedCheck b2001 || distinguishes numericPairs b2001 || distinguishes (singletonReturnKey 10) b2001) = true := by
  rw [baseline2001, Bool.true_or]

def b2002 : Bucket := ([1727, 220, 597], [[7, 5, 4, 4, 2, 2, 2, 2, 1]])

private theorem hs2002 : b2002.2.all (fun w => decide (numericShortKey w = b2002.1)) = true := by decide +kernel

private theorem baseline2002 : (mixedCheck b2002 || distinguishes numericPairs b2002) = true := by
  rw [show mixedCheck b2002 = true from (numericMixedCheck_eq b2002).symm.trans (by decide +kernel : numericMixedCheck b2002 = true), Bool.true_or]

private theorem pass2002 : (mixedCheck b2002 || distinguishes numericPairs b2002 || distinguishes (singletonReturnKey 10) b2002) = true := by
  rw [baseline2002, Bool.true_or]

def b2003 : Bucket := ([1727, 231, 651], [[9, 4, 3, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2003 : b2003.2.all (fun w => decide (numericShortKey w = b2003.1)) = true := by decide +kernel

private theorem baseline2003 : (mixedCheck b2003 || distinguishes numericPairs b2003) = true := by
  rw [show mixedCheck b2003 = true from (numericMixedCheck_eq b2003).symm.trans (by decide +kernel : numericMixedCheck b2003 = true), Bool.true_or]

private theorem pass2003 : (mixedCheck b2003 || distinguishes numericPairs b2003 || distinguishes (singletonReturnKey 10) b2003) = true := by
  rw [baseline2003, Bool.true_or]

def b2004 : Bucket := ([1728, 221, 597], [[7, 5, 5, 3, 2, 2, 2, 2, 1]])

private theorem hs2004 : b2004.2.all (fun w => decide (numericShortKey w = b2004.1)) = true := by decide +kernel

private theorem baseline2004 : (mixedCheck b2004 || distinguishes numericPairs b2004) = true := by
  rw [show mixedCheck b2004 = true from (numericMixedCheck_eq b2004).symm.trans (by decide +kernel : numericMixedCheck b2004 = true), Bool.true_or]

private theorem pass2004 : (mixedCheck b2004 || distinguishes numericPairs b2004 || distinguishes (singletonReturnKey 10) b2004) = true := by
  rw [baseline2004, Bool.true_or]

def b2005 : Bucket := ([1729, 219, 590], [[7, 7, 5, 3, 3, 2, 1, 1]])

private theorem hs2005 : b2005.2.all (fun w => decide (numericShortKey w = b2005.1)) = true := by decide +kernel

private theorem baseline2005 : (mixedCheck b2005 || distinguishes numericPairs b2005) = true := by
  rw [show mixedCheck b2005 = true from (numericMixedCheck_eq b2005).symm.trans (by decide +kernel : numericMixedCheck b2005 = true), Bool.true_or]

private theorem pass2005 : (mixedCheck b2005 || distinguishes numericPairs b2005 || distinguishes (singletonReturnKey 10) b2005) = true := by
  rw [baseline2005, Bool.true_or]

def b2006 : Bucket := ([1729, 223, 620], [[8, 5, 3, 3, 3, 3, 2, 1, 1]])

private theorem hs2006 : b2006.2.all (fun w => decide (numericShortKey w = b2006.1)) = true := by decide +kernel

private theorem baseline2006 : (mixedCheck b2006 || distinguishes numericPairs b2006) = true := by
  rw [show mixedCheck b2006 = true from (numericMixedCheck_eq b2006).symm.trans (by decide +kernel : numericMixedCheck b2006 = true), Bool.true_or]

private theorem pass2006 : (mixedCheck b2006 || distinguishes numericPairs b2006 || distinguishes (singletonReturnKey 10) b2006) = true := by
  rw [baseline2006, Bool.true_or]

def b2007 : Bucket := ([1730, 218, 590], [[6, 5, 4, 4, 3, 2, 2, 1, 1, 1]])

private theorem hs2007 : b2007.2.all (fun w => decide (numericShortKey w = b2007.1)) = true := by decide +kernel

private theorem baseline2007 : (mixedCheck b2007 || distinguishes numericPairs b2007) = true := by
  rw [show mixedCheck b2007 = true from (numericMixedCheck_eq b2007).symm.trans (by decide +kernel : numericMixedCheck b2007 = true), Bool.true_or]

private theorem pass2007 : (mixedCheck b2007 || distinguishes numericPairs b2007 || distinguishes (singletonReturnKey 10) b2007) = true := by
  rw [baseline2007, Bool.true_or]

def b2008 : Bucket := ([1730, 228, 647], [[9, 4, 4, 4, 3, 2, 1, 1, 1], [9, 6, 5, 4, 1, 1, 1, 1, 1]])

private theorem hs2008 : b2008.2.all (fun w => decide (numericShortKey w = b2008.1)) = true := by decide +kernel

private theorem baseline2008 : (mixedCheck b2008 || distinguishes numericPairs b2008) = true := by
  rw [show mixedCheck b2008 = true from (numericMixedCheck_eq b2008).symm.trans (by decide +kernel : numericMixedCheck b2008 = true), Bool.true_or]

private theorem pass2008 : (mixedCheck b2008 || distinguishes numericPairs b2008 || distinguishes (singletonReturnKey 10) b2008) = true := by
  rw [baseline2008, Bool.true_or]

def b2009 : Bucket := ([1730, 229, 648], [[8, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2009 : b2009.2.all (fun w => decide (numericShortKey w = b2009.1)) = true := by decide +kernel

private theorem baseline2009 : (mixedCheck b2009 || distinguishes numericPairs b2009) = true := by
  rw [show mixedCheck b2009 = true from (numericMixedCheck_eq b2009).symm.trans (by decide +kernel : numericMixedCheck b2009 = true), Bool.true_or]

private theorem pass2009 : (mixedCheck b2009 || distinguishes numericPairs b2009 || distinguishes (singletonReturnKey 10) b2009) = true := by
  rw [baseline2009, Bool.true_or]

def b2010 : Bucket := ([1730, 231, 658], [[8, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2010 : b2010.2.all (fun w => decide (numericShortKey w = b2010.1)) = true := by decide +kernel

private theorem baseline2010 : (mixedCheck b2010 || distinguishes numericPairs b2010) = true := by
  rw [show mixedCheck b2010 = true from (numericMixedCheck_eq b2010).symm.trans (by decide +kernel : numericMixedCheck b2010 = true), Bool.true_or]

private theorem pass2010 : (mixedCheck b2010 || distinguishes numericPairs b2010 || distinguishes (singletonReturnKey 10) b2010) = true := by
  rw [baseline2010, Bool.true_or]

def b2011 : Bucket := ([1730, 233, 666], [[9, 6, 4, 4, 1, 1, 1, 1, 1, 1]])

private theorem hs2011 : b2011.2.all (fun w => decide (numericShortKey w = b2011.1)) = true := by decide +kernel

private theorem baseline2011 : (mixedCheck b2011 || distinguishes numericPairs b2011) = true := by
  rw [show mixedCheck b2011 = true from (numericMixedCheck_eq b2011).symm.trans (by decide +kernel : numericMixedCheck b2011 = true), Bool.true_or]

private theorem pass2011 : (mixedCheck b2011 || distinguishes numericPairs b2011 || distinguishes (singletonReturnKey 10) b2011) = true := by
  rw [baseline2011, Bool.true_or]

def b2012 : Bucket := ([1731, 240, 697], [[10, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2012 : b2012.2.all (fun w => decide (numericShortKey w = b2012.1)) = true := by decide +kernel

private theorem baseline2012 : (mixedCheck b2012 || distinguishes numericPairs b2012) = true := by
  rw [show mixedCheck b2012 = true from (numericMixedCheck_eq b2012).symm.trans (by decide +kernel : numericMixedCheck b2012 = true), Bool.true_or]

private theorem pass2012 : (mixedCheck b2012 || distinguishes numericPairs b2012 || distinguishes (singletonReturnKey 10) b2012) = true := by
  rw [baseline2012, Bool.true_or]

def b2013 : Bucket := ([1734, 232, 645], [[8, 7, 3, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2013 : b2013.2.all (fun w => decide (numericShortKey w = b2013.1)) = true := by decide +kernel

private theorem baseline2013 : (mixedCheck b2013 || distinguishes numericPairs b2013) = true := by
  rw [show mixedCheck b2013 = true from (numericMixedCheck_eq b2013).symm.trans (by decide +kernel : numericMixedCheck b2013 = true), Bool.true_or]

private theorem pass2013 : (mixedCheck b2013 || distinguishes numericPairs b2013 || distinguishes (singletonReturnKey 10) b2013) = true := by
  rw [baseline2013, Bool.true_or]

def b2014 : Bucket := ([1735, 219, 599], [[8, 5, 5, 3, 3, 3, 1, 1], [8, 6, 6, 3, 3, 1, 1, 1]])

private theorem hs2014 : b2014.2.all (fun w => decide (numericShortKey w = b2014.1)) = true := by decide +kernel

private theorem baseline2014 : (mixedCheck b2014 || distinguishes numericPairs b2014) = true := by
  rw [show mixedCheck b2014 = true from (numericMixedCheck_eq b2014).symm.trans (by decide +kernel : numericMixedCheck b2014 = true), Bool.true_or]

private theorem pass2014 : (mixedCheck b2014 || distinguishes numericPairs b2014 || distinguishes (singletonReturnKey 10) b2014) = true := by
  rw [baseline2014, Bool.true_or]

def b2015 : Bucket := ([1736, 227, 644], [[8, 4, 4, 4, 3, 2, 1, 1, 1, 1]])

private theorem hs2015 : b2015.2.all (fun w => decide (numericShortKey w = b2015.1)) = true := by decide +kernel

private theorem baseline2015 : (mixedCheck b2015 || distinguishes numericPairs b2015) = true := by
  rw [show mixedCheck b2015 = true from (numericMixedCheck_eq b2015).symm.trans (by decide +kernel : numericMixedCheck b2015 = true), Bool.true_or]

private theorem pass2015 : (mixedCheck b2015 || distinguishes numericPairs b2015 || distinguishes (singletonReturnKey 10) b2015) = true := by
  rw [baseline2015, Bool.true_or]

def b2016 : Bucket := ([1737, 216, 589], [[8, 5, 4, 4, 4, 2, 1, 1], [8, 6, 5, 5, 2, 1, 1, 1]])

private theorem hs2016 : b2016.2.all (fun w => decide (numericShortKey w = b2016.1)) = true := by decide +kernel

private theorem baseline2016 : (mixedCheck b2016 || distinguishes numericPairs b2016) = true := by
  rw [show mixedCheck b2016 = true from (numericMixedCheck_eq b2016).symm.trans (by decide +kernel : numericMixedCheck b2016 = true), Bool.true_or]

private theorem pass2016 : (mixedCheck b2016 || distinguishes numericPairs b2016 || distinguishes (singletonReturnKey 10) b2016) = true := by
  rw [baseline2016, Bool.true_or]

def b2017 : Bucket := ([1737, 230, 633], [[7, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2017 : b2017.2.all (fun w => decide (numericShortKey w = b2017.1)) = true := by decide +kernel

private theorem baseline2017 : (mixedCheck b2017 || distinguishes numericPairs b2017) = true := by
  rw [show mixedCheck b2017 = true from (numericMixedCheck_eq b2017).symm.trans (by decide +kernel : numericMixedCheck b2017 = true), Bool.true_or]

private theorem pass2017 : (mixedCheck b2017 || distinguishes numericPairs b2017 || distinguishes (singletonReturnKey 10) b2017) = true := by
  rw [baseline2017, Bool.true_or]

def b2018 : Bucket := ([1739, 223, 620], [[7, 5, 3, 3, 3, 2, 2, 2, 1, 1]])

private theorem hs2018 : b2018.2.all (fun w => decide (numericShortKey w = b2018.1)) = true := by decide +kernel

private theorem baseline2018 : (mixedCheck b2018 || distinguishes numericPairs b2018) = true := by
  rw [show mixedCheck b2018 = true from (numericMixedCheck_eq b2018).symm.trans (by decide +kernel : numericMixedCheck b2018 = true), Bool.true_or]

private theorem pass2018 : (mixedCheck b2018 || distinguishes numericPairs b2018 || distinguishes (singletonReturnKey 10) b2018) = true := by
  rw [baseline2018, Bool.true_or]

def b2019 : Bucket := ([1743, 238, 685], [[9, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2019 : b2019.2.all (fun w => decide (numericShortKey w = b2019.1)) = true := by decide +kernel

private theorem baseline2019 : (mixedCheck b2019 || distinguishes numericPairs b2019) = true := by
  rw [show mixedCheck b2019 = true from (numericMixedCheck_eq b2019).symm.trans (by decide +kernel : numericMixedCheck b2019 = true), Bool.true_or]

private theorem pass2019 : (mixedCheck b2019 || distinguishes numericPairs b2019 || distinguishes (singletonReturnKey 10) b2019) = true := by
  rw [baseline2019, Bool.true_or]

def b2020 : Bucket := ([1745, 218, 587], [[7, 6, 5, 4, 2, 2, 2, 1]])

private theorem hs2020 : b2020.2.all (fun w => decide (numericShortKey w = b2020.1)) = true := by decide +kernel

private theorem baseline2020 : (mixedCheck b2020 || distinguishes numericPairs b2020) = true := by
  rw [show mixedCheck b2020 = true from (numericMixedCheck_eq b2020).symm.trans (by decide +kernel : numericMixedCheck b2020 = true), Bool.true_or]

private theorem pass2020 : (mixedCheck b2020 || distinguishes numericPairs b2020 || distinguishes (singletonReturnKey 10) b2020) = true := by
  rw [baseline2020, Bool.true_or]

def b2021 : Bucket := ([1749, 236, 665], [[8, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2021 : b2021.2.all (fun w => decide (numericShortKey w = b2021.1)) = true := by decide +kernel

private theorem baseline2021 : (mixedCheck b2021 || distinguishes numericPairs b2021) = true := by
  rw [show mixedCheck b2021 = true from (numericMixedCheck_eq b2021).symm.trans (by decide +kernel : numericMixedCheck b2021 = true), Bool.true_or]

private theorem pass2021 : (mixedCheck b2021 || distinguishes numericPairs b2021 || distinguishes (singletonReturnKey 10) b2021) = true := by
  rw [baseline2021, Bool.true_or]

def b2022 : Bucket := ([1750, 217, 594], [[7, 5, 4, 4, 3, 3, 1, 1, 1]])

private theorem hs2022 : b2022.2.all (fun w => decide (numericShortKey w = b2022.1)) = true := by decide +kernel

private theorem baseline2022 : (mixedCheck b2022 || distinguishes numericPairs b2022) = true := by
  rw [show mixedCheck b2022 = true from (numericMixedCheck_eq b2022).symm.trans (by decide +kernel : numericMixedCheck b2022 = true), Bool.true_or]

private theorem pass2022 : (mixedCheck b2022 || distinguishes numericPairs b2022 || distinguishes (singletonReturnKey 10) b2022) = true := by
  rw [baseline2022, Bool.true_or]

def b2023 : Bucket := ([1750, 239, 679], [[9, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2023 : b2023.2.all (fun w => decide (numericShortKey w = b2023.1)) = true := by decide +kernel

private theorem baseline2023 : (mixedCheck b2023 || distinguishes numericPairs b2023) = true := by
  rw [show mixedCheck b2023 = true from (numericMixedCheck_eq b2023).symm.trans (by decide +kernel : numericMixedCheck b2023 = true), Bool.true_or]

private theorem pass2023 : (mixedCheck b2023 || distinguishes numericPairs b2023 || distinguishes (singletonReturnKey 10) b2023) = true := by
  rw [baseline2023, Bool.true_or]

def b2024 : Bucket := ([1751, 227, 642], [[8, 5, 3, 3, 3, 3, 1, 1, 1, 1]])

private theorem hs2024 : b2024.2.all (fun w => decide (numericShortKey w = b2024.1)) = true := by decide +kernel

private theorem baseline2024 : (mixedCheck b2024 || distinguishes numericPairs b2024) = true := by
  rw [show mixedCheck b2024 = true from (numericMixedCheck_eq b2024).symm.trans (by decide +kernel : numericMixedCheck b2024 = true), Bool.true_or]

private theorem pass2024 : (mixedCheck b2024 || distinguishes numericPairs b2024 || distinguishes (singletonReturnKey 10) b2024) = true := by
  rw [baseline2024, Bool.true_or]

def b2025 : Bucket := ([1752, 231, 654], [[8, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1]])

private theorem hs2025 : b2025.2.all (fun w => decide (numericShortKey w = b2025.1)) = true := by decide +kernel

private theorem baseline2025 : (mixedCheck b2025 || distinguishes numericPairs b2025) = true := by
  rw [show mixedCheck b2025 = true from (numericMixedCheck_eq b2025).symm.trans (by decide +kernel : numericMixedCheck b2025 = true), Bool.true_or]

private theorem pass2025 : (mixedCheck b2025 || distinguishes numericPairs b2025 || distinguishes (singletonReturnKey 10) b2025) = true := by
  rw [baseline2025, Bool.true_or]

def b2026 : Bucket := ([1755, 227, 626], [[7, 7, 5, 3, 2, 1, 1, 1, 1, 1]])

private theorem hs2026 : b2026.2.all (fun w => decide (numericShortKey w = b2026.1)) = true := by decide +kernel

private theorem baseline2026 : (mixedCheck b2026 || distinguishes numericPairs b2026) = true := by
  rw [show mixedCheck b2026 = true from (numericMixedCheck_eq b2026).symm.trans (by decide +kernel : numericMixedCheck b2026 = true), Bool.true_or]

private theorem pass2026 : (mixedCheck b2026 || distinguishes numericPairs b2026 || distinguishes (singletonReturnKey 10) b2026) = true := by
  rw [baseline2026, Bool.true_or]

def b2027 : Bucket := ([1757, 230, 643], [[7, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2027 : b2027.2.all (fun w => decide (numericShortKey w = b2027.1)) = true := by decide +kernel

private theorem baseline2027 : (mixedCheck b2027 || distinguishes numericPairs b2027) = true := by
  rw [show mixedCheck b2027 = true from (numericMixedCheck_eq b2027).symm.trans (by decide +kernel : numericMixedCheck b2027 = true), Bool.true_or]

private theorem pass2027 : (mixedCheck b2027 || distinguishes numericPairs b2027 || distinguishes (singletonReturnKey 10) b2027) = true := by
  rw [baseline2027, Bool.true_or]

def b2028 : Bucket := ([1758, 225, 628], [[8, 5, 3, 3, 3, 2, 2, 2, 1]])

private theorem hs2028 : b2028.2.all (fun w => decide (numericShortKey w = b2028.1)) = true := by decide +kernel

private theorem baseline2028 : (mixedCheck b2028 || distinguishes numericPairs b2028) = true := by
  rw [show mixedCheck b2028 = true from (numericMixedCheck_eq b2028).symm.trans (by decide +kernel : numericMixedCheck b2028 = true), Bool.true_or]

private theorem pass2028 : (mixedCheck b2028 || distinguishes numericPairs b2028 || distinguishes (singletonReturnKey 10) b2028) = true := by
  rw [baseline2028, Bool.true_or]

def b2029 : Bucket := ([1758, 228, 632], [[8, 6, 4, 2, 2, 2, 2, 2, 1]])

private theorem hs2029 : b2029.2.all (fun w => decide (numericShortKey w = b2029.1)) = true := by decide +kernel

private theorem baseline2029 : (mixedCheck b2029 || distinguishes numericPairs b2029) = true := by
  rw [show mixedCheck b2029 = true from (numericMixedCheck_eq b2029).symm.trans (by decide +kernel : numericMixedCheck b2029 = true), Bool.true_or]

private theorem pass2029 : (mixedCheck b2029 || distinguishes numericPairs b2029 || distinguishes (singletonReturnKey 10) b2029) = true := by
  rw [baseline2029, Bool.true_or]

def b2030 : Bucket := ([1760, 220, 605], [[7, 6, 5, 4, 3, 1, 1, 1, 1]])

private theorem hs2030 : b2030.2.all (fun w => decide (numericShortKey w = b2030.1)) = true := by decide +kernel

private theorem baseline2030 : (mixedCheck b2030 || distinguishes numericPairs b2030) = true := by
  rw [show mixedCheck b2030 = true from (numericMixedCheck_eq b2030).symm.trans (by decide +kernel : numericMixedCheck b2030 = true), Bool.true_or]

private theorem pass2030 : (mixedCheck b2030 || distinguishes numericPairs b2030 || distinguishes (singletonReturnKey 10) b2030) = true := by
  rw [baseline2030, Bool.true_or]

def b2031 : Bucket := ([1760, 229, 649], [[7, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2031 : b2031.2.all (fun w => decide (numericShortKey w = b2031.1)) = true := by decide +kernel

private theorem baseline2031 : (mixedCheck b2031 || distinguishes numericPairs b2031) = true := by
  rw [show mixedCheck b2031 = true from (numericMixedCheck_eq b2031).symm.trans (by decide +kernel : numericMixedCheck b2031 = true), Bool.true_or]

private theorem pass2031 : (mixedCheck b2031 || distinguishes numericPairs b2031 || distinguishes (singletonReturnKey 10) b2031) = true := by
  rw [baseline2031, Bool.true_or]

def b2032 : Bucket := ([1762, 225, 627], [[7, 6, 4, 4, 3, 1, 1, 1, 1, 1]])

private theorem hs2032 : b2032.2.all (fun w => decide (numericShortKey w = b2032.1)) = true := by decide +kernel

private theorem baseline2032 : (mixedCheck b2032 || distinguishes numericPairs b2032) = true := by
  rw [show mixedCheck b2032 = true from (numericMixedCheck_eq b2032).symm.trans (by decide +kernel : numericMixedCheck b2032 = true), Bool.true_or]

private theorem pass2032 : (mixedCheck b2032 || distinguishes numericPairs b2032 || distinguishes (singletonReturnKey 10) b2032) = true := by
  rw [baseline2032, Bool.true_or]

def b2033 : Bucket := ([1762, 228, 644], [[9, 5, 3, 3, 3, 3, 1, 1, 1], [9, 6, 6, 2, 2, 1, 1, 1, 1]])

private theorem hs2033 : b2033.2.all (fun w => decide (numericShortKey w = b2033.1)) = true := by decide +kernel

private theorem baseline2033 : (mixedCheck b2033 || distinguishes numericPairs b2033) = true := by
  rw [show mixedCheck b2033 = true from (numericMixedCheck_eq b2033).symm.trans (by decide +kernel : numericMixedCheck b2033 = true), Bool.true_or]

private theorem pass2033 : (mixedCheck b2033 || distinguishes numericPairs b2033 || distinguishes (singletonReturnKey 10) b2033) = true := by
  rw [baseline2033, Bool.true_or]

def b2034 : Bucket := ([1763, 231, 654], [[7, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2034 : b2034.2.all (fun w => decide (numericShortKey w = b2034.1)) = true := by decide +kernel

private theorem baseline2034 : (mixedCheck b2034 || distinguishes numericPairs b2034) = true := by
  rw [show mixedCheck b2034 = true from (numericMixedCheck_eq b2034).symm.trans (by decide +kernel : numericMixedCheck b2034 = true), Bool.true_or]

private theorem pass2034 : (mixedCheck b2034 || distinguishes numericPairs b2034 || distinguishes (singletonReturnKey 10) b2034) = true := by
  rw [baseline2034, Bool.true_or]

def b2035 : Bucket := ([1764, 236, 670], [[8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2035 : b2035.2.all (fun w => decide (numericShortKey w = b2035.1)) = true := by decide +kernel

private theorem baseline2035 : (mixedCheck b2035 || distinguishes numericPairs b2035) = true := by
  rw [show mixedCheck b2035 = true from (numericMixedCheck_eq b2035).symm.trans (by decide +kernel : numericMixedCheck b2035 = true), Bool.true_or]

private theorem pass2035 : (mixedCheck b2035 || distinguishes numericPairs b2035 || distinguishes (singletonReturnKey 10) b2035) = true := by
  rw [baseline2035, Bool.true_or]

def b2036 : Bucket := ([1765, 228, 646], [[8, 4, 4, 3, 2, 2, 2, 2, 1, 1]])

private theorem hs2036 : b2036.2.all (fun w => decide (numericShortKey w = b2036.1)) = true := by decide +kernel

private theorem baseline2036 : (mixedCheck b2036 || distinguishes numericPairs b2036) = true := by
  rw [show mixedCheck b2036 = true from (numericMixedCheck_eq b2036).symm.trans (by decide +kernel : numericMixedCheck b2036 = true), Bool.true_or]

private theorem pass2036 : (mixedCheck b2036 || distinguishes numericPairs b2036 || distinguishes (singletonReturnKey 10) b2036) = true := by
  rw [baseline2036, Bool.true_or]

def b2037 : Bucket := ([1766, 236, 678], [[10, 4, 3, 3, 3, 2, 1, 1, 1, 1], [10, 6, 5, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2037 : b2037.2.all (fun w => decide (numericShortKey w = b2037.1)) = true := by decide +kernel

private theorem baseline2037 : (mixedCheck b2037 || distinguishes numericPairs b2037) = true := by
  rw [show mixedCheck b2037 = true from (numericMixedCheck_eq b2037).symm.trans (by decide +kernel : numericMixedCheck b2037 = true), Bool.true_or]

private theorem pass2037 : (mixedCheck b2037 || distinguishes numericPairs b2037 || distinguishes (singletonReturnKey 10) b2037) = true := by
  rw [baseline2037, Bool.true_or]

def b2038 : Bucket := ([1767, 226, 625], [[6, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2038 : b2038.2.all (fun w => decide (numericShortKey w = b2038.1)) = true := by decide +kernel

private theorem baseline2038 : (mixedCheck b2038 || distinguishes numericPairs b2038) = true := by
  rw [show mixedCheck b2038 = true from (numericMixedCheck_eq b2038).symm.trans (by decide +kernel : numericMixedCheck b2038 = true), Bool.true_or]

private theorem pass2038 : (mixedCheck b2038 || distinguishes numericPairs b2038 || distinguishes (singletonReturnKey 10) b2038) = true := by
  rw [baseline2038, Bool.true_or]

def b2039 : Bucket := ([1767, 231, 640], [[7, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2039 : b2039.2.all (fun w => decide (numericShortKey w = b2039.1)) = true := by decide +kernel

private theorem baseline2039 : (mixedCheck b2039 || distinguishes numericPairs b2039) = true := by
  rw [show mixedCheck b2039 = true from (numericMixedCheck_eq b2039).symm.trans (by decide +kernel : numericMixedCheck b2039 = true), Bool.true_or]

private theorem pass2039 : (mixedCheck b2039 || distinguishes numericPairs b2039 || distinguishes (singletonReturnKey 10) b2039) = true := by
  rw [baseline2039, Bool.true_or]

def b2040 : Bucket := ([1767, 233, 655], [[7, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2040 : b2040.2.all (fun w => decide (numericShortKey w = b2040.1)) = true := by decide +kernel

private theorem baseline2040 : (mixedCheck b2040 || distinguishes numericPairs b2040) = true := by
  rw [show mixedCheck b2040 = true from (numericMixedCheck_eq b2040).symm.trans (by decide +kernel : numericMixedCheck b2040 = true), Bool.true_or]

private theorem pass2040 : (mixedCheck b2040 || distinguishes numericPairs b2040 || distinguishes (singletonReturnKey 10) b2040) = true := by
  rw [baseline2040, Bool.true_or]

def b2041 : Bucket := ([1767, 234, 670], [[8, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1]])

private theorem hs2041 : b2041.2.all (fun w => decide (numericShortKey w = b2041.1)) = true := by decide +kernel

private theorem baseline2041 : (mixedCheck b2041 || distinguishes numericPairs b2041) = true := by
  rw [show mixedCheck b2041 = true from (numericMixedCheck_eq b2041).symm.trans (by decide +kernel : numericMixedCheck b2041 = true), Bool.true_or]

private theorem pass2041 : (mixedCheck b2041 || distinguishes numericPairs b2041 || distinguishes (singletonReturnKey 10) b2041) = true := by
  rw [baseline2041, Bool.true_or]

def b2042 : Bucket := ([1768, 230, 658], [[8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1]])

private theorem hs2042 : b2042.2.all (fun w => decide (numericShortKey w = b2042.1)) = true := by decide +kernel

private theorem baseline2042 : (mixedCheck b2042 || distinguishes numericPairs b2042) = true := by
  rw [show mixedCheck b2042 = true from (numericMixedCheck_eq b2042).symm.trans (by decide +kernel : numericMixedCheck b2042 = true), Bool.true_or]

private theorem pass2042 : (mixedCheck b2042 || distinguishes numericPairs b2042 || distinguishes (singletonReturnKey 10) b2042) = true := by
  rw [baseline2042, Bool.true_or]

def b2043 : Bucket := ([1769, 224, 618], [[7, 7, 4, 4, 2, 2, 1, 1, 1]])

private theorem hs2043 : b2043.2.all (fun w => decide (numericShortKey w = b2043.1)) = true := by decide +kernel

private theorem baseline2043 : (mixedCheck b2043 || distinguishes numericPairs b2043) = true := by
  rw [show mixedCheck b2043 = true from (numericMixedCheck_eq b2043).symm.trans (by decide +kernel : numericMixedCheck b2043 = true), Bool.true_or]

private theorem pass2043 : (mixedCheck b2043 || distinguishes numericPairs b2043 || distinguishes (singletonReturnKey 10) b2043) = true := by
  rw [baseline2043, Bool.true_or]

def b2044 : Bucket := ([1769, 235, 662], [[8, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1]])

private theorem hs2044 : b2044.2.all (fun w => decide (numericShortKey w = b2044.1)) = true := by decide +kernel

private theorem baseline2044 : (mixedCheck b2044 || distinguishes numericPairs b2044) = true := by
  rw [show mixedCheck b2044 = true from (numericMixedCheck_eq b2044).symm.trans (by decide +kernel : numericMixedCheck b2044 = true), Bool.true_or]

private theorem pass2044 : (mixedCheck b2044 || distinguishes numericPairs b2044 || distinguishes (singletonReturnKey 10) b2044) = true := by
  rw [baseline2044, Bool.true_or]

def b2045 : Bucket := ([1770, 233, 673], [[9, 4, 4, 4, 2, 2, 1, 1, 1, 1]])

private theorem hs2045 : b2045.2.all (fun w => decide (numericShortKey w = b2045.1)) = true := by decide +kernel

private theorem baseline2045 : (mixedCheck b2045 || distinguishes numericPairs b2045) = true := by
  rw [show mixedCheck b2045 = true from (numericMixedCheck_eq b2045).symm.trans (by decide +kernel : numericMixedCheck b2045 = true), Bool.true_or]

private theorem pass2045 : (mixedCheck b2045 || distinguishes numericPairs b2045 || distinguishes (singletonReturnKey 10) b2045) = true := by
  rw [baseline2045, Bool.true_or]

def b2046 : Bucket := ([1771, 230, 651], [[7, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1]])

private theorem hs2046 : b2046.2.all (fun w => decide (numericShortKey w = b2046.1)) = true := by decide +kernel

private theorem baseline2046 : (mixedCheck b2046 || distinguishes numericPairs b2046) = true := by
  rw [show mixedCheck b2046 = true from (numericMixedCheck_eq b2046).symm.trans (by decide +kernel : numericMixedCheck b2046 = true), Bool.true_or]

private theorem pass2046 : (mixedCheck b2046 || distinguishes numericPairs b2046 || distinguishes (singletonReturnKey 10) b2046) = true := by
  rw [baseline2046, Bool.true_or]

def b2047 : Bucket := ([1771, 240, 697], [[10, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1]])

private theorem hs2047 : b2047.2.all (fun w => decide (numericShortKey w = b2047.1)) = true := by decide +kernel

private theorem baseline2047 : (mixedCheck b2047 || distinguishes numericPairs b2047) = true := by
  rw [show mixedCheck b2047 = true from (numericMixedCheck_eq b2047).symm.trans (by decide +kernel : numericMixedCheck b2047 = true), Bool.true_or]

private theorem pass2047 : (mixedCheck b2047 || distinguishes numericPairs b2047 || distinguishes (singletonReturnKey 10) b2047) = true := by
  rw [baseline2047, Bool.true_or]

def chunk31 : List Bucket := [b1984, b1985, b1986, b1987, b1988, b1989, b1990, b1991, b1992, b1993, b1994, b1995, b1996, b1997, b1998, b1999, b2000, b2001, b2002, b2003, b2004, b2005, b2006, b2007, b2008, b2009, b2010, b2011, b2012, b2013, b2014, b2015, b2016, b2017, b2018, b2019, b2020, b2021, b2022, b2023, b2024, b2025, b2026, b2027, b2028, b2029, b2030, b2031, b2032, b2033, b2034, b2035, b2036, b2037, b2038, b2039, b2040, b2041, b2042, b2043, b2044, b2045, b2046, b2047]

theorem chunk31_checks : chunk31.all (fun g => mixedCheck g || distinguishes numericPairs g || distinguishes (singletonReturnKey 10) g) = true := by
  simp only [chunk31, List.all_cons, List.all_nil, Bool.true_and, pass1984, pass1985, pass1986, pass1987, pass1988, pass1989, pass1990, pass1991, pass1992, pass1993, pass1994, pass1995, pass1996, pass1997, pass1998, pass1999, pass2000, pass2001, pass2002, pass2003, pass2004, pass2005, pass2006, pass2007, pass2008, pass2009, pass2010, pass2011, pass2012, pass2013, pass2014, pass2015, pass2016, pass2017, pass2018, pass2019, pass2020, pass2021, pass2022, pass2023, pass2024, pass2025, pass2026, pass2027, pass2028, pass2029, pass2030, pass2031, pass2032, pass2033, pass2034, pass2035, pass2036, pass2037, pass2038, pass2039, pass2040, pass2041, pass2042, pass2043, pass2044, pass2045, pass2046, pass2047]

theorem chunk31_keys : chunk31.all (fun g => g.2.all (fun w => decide (numericShortKey w = g.1))) = true := by
  simp only [chunk31, List.all_cons, List.all_nil, Bool.true_and, hs1984, hs1985, hs1986, hs1987, hs1988, hs1989, hs1990, hs1991, hs1992, hs1993, hs1994, hs1995, hs1996, hs1997, hs1998, hs1999, hs2000, hs2001, hs2002, hs2003, hs2004, hs2005, hs2006, hs2007, hs2008, hs2009, hs2010, hs2011, hs2012, hs2013, hs2014, hs2015, hs2016, hs2017, hs2018, hs2019, hs2020, hs2021, hs2022, hs2023, hs2024, hs2025, hs2026, hs2027, hs2028, hs2029, hs2030, hs2031, hs2032, hs2033, hs2034, hs2035, hs2036, hs2037, hs2038, hs2039, hs2040, hs2041, hs2042, hs2043, hs2044, hs2045, hs2046, hs2047]

end AllDiagrams.NumericCompact29
