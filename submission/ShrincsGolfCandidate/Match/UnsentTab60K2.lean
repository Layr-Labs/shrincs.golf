import ShrincsGolfCandidate.Match.UnsentTab60K1

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Cost
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 3000000

def keyTop8g := grid Nat.mul 18447261662779191468 1501 keyTop7 keyTop7

def keyTop8f (_ : ℕ) := 20803840482347257985

def keyTop8hllll : Hull :=
  (.fork 2 (.ray 20844403863772136785 204772434395133 9891840028592987)
    (.ray 20874377705256879921 145330421406165 9302817461076738))
theorem keyTop8hllll_ok : keyTop8hllll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlllrl : Hull :=
  (.ray 20919572110136062542 96520446428090 9934115082486924)
theorem keyTop8hlllrl_ok : keyTop8hlllrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlllrr : Hull :=
  (.fork 11 (.ray 20968538240047378556 67003415997215 10811847847626921)
    (.ray 21022633698670606493 48617139322891 6603281066110135))
theorem keyTop8hlllrr_ok : keyTop8hlllrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlllr := Hull.fork 7 keyTop8hlllrl keyTop8hlllrr
theorem keyTop8hlllr_ok : keyTop8hlllr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlllrl_ok, keyTop8hlllrr_ok⟩

def keyTop8hlll := Hull.fork 4 keyTop8hllll keyTop8hlllr
theorem keyTop8hlll_ok : keyTop8hlll.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hllll_ok, keyTop8hlllr_ok⟩

def keyTop8hllrll : Hull :=
  (.ray 21074659172468880762 36466407646173 2765642079696055)
theorem keyTop8hllrll_ok : keyTop8hllrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hllrlr : Hull :=
  (.fork 32 (.ray 21122390612273774781 28275330454316 2336706018886898)
    (.ray 21167782416790603002 22663841338333 1983966338640583))
theorem keyTop8hllrlr_ok : keyTop8hllrlr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hllrl := Hull.fork 23 keyTop8hllrll keyTop8hllrlr
theorem keyTop8hllrl_ok : keyTop8hllrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hllrll_ok, keyTop8hllrlr_ok⟩

def keyTop8hllrrl : Hull :=
  (.ray 21216411885793166443 18166001809918 2562590974507684)
theorem keyTop8hllrrl_ok : keyTop8hllrrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hllrrr : Hull :=
  (.fork 80 (.ray 21268488691289892529 14722748503860 2633637096203298)
    (.ray 21320768864950213821 12199045485353 1622774997170564))
theorem keyTop8hllrrr_ok : keyTop8hllrrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hllrr := Hull.fork 60 keyTop8hllrrl keyTop8hllrrr
theorem keyTop8hllrr_ok : keyTop8hllrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hllrrl_ok, keyTop8hllrrr_ok⟩

def keyTop8hllr := Hull.fork 43 keyTop8hllrl keyTop8hllrr
theorem keyTop8hllr_ok : keyTop8hllr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hllrl_ok, keyTop8hllrr_ok⟩

def keyTop8hll := Hull.fork 16 keyTop8hlll keyTop8hllr
theorem keyTop8hll_ok : keyTop8hll.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlll_ok, keyTop8hllr_ok⟩

def keyTop8hlrll : Hull :=
  (.fork 136 (.ray 21371481205342315233 10334042054469 1197024219963504)
    (.ray 21439734827228304592 8375288287883 982624714637823))
theorem keyTop8hlrll_ok : keyTop8hlrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrlrl : Hull :=
  (.ray 21501370915820545526 6939636491790 1234767026380620)
theorem keyTop8hlrlrl_ok : keyTop8hlrlrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrlrr : Hull :=
  (.fork 280 (.ray 21561293016037288529 5878697266519 1047360909811887)
    (.ray 21621968541318337008 5035344379838 675889915214591))
theorem keyTop8hlrlrr_ok : keyTop8hlrlrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrlr := Hull.fork 220 keyTop8hlrlrl keyTop8hlrlrr
theorem keyTop8hlrlr_ok : keyTop8hlrlr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrlrl_ok, keyTop8hlrlrr_ok⟩

def keyTop8hlrl := Hull.fork 169 keyTop8hlrll keyTop8hlrlr
theorem keyTop8hlrl_ok : keyTop8hlrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrll_ok, keyTop8hlrlr_ok⟩

def keyTop8hlrrll : Hull :=
  (.ray 21682391395163417388 4360948612397 574718583996815)
theorem keyTop8hlrrll_ok : keyTop8hlrrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrrlr : Hull :=
  (.fork 538 (.ray 21747337200049941559 3776876289955 645250512892498)
    (.ray 21811817852534941954 3307411705329 717348849884326))
theorem keyTop8hlrrlr_ok : keyTop8hlrrlr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrrl := Hull.fork 435 keyTop8hlrrll keyTop8hlrrlr
theorem keyTop8hlrrl_ok : keyTop8hlrrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrrll_ok, keyTop8hlrrlr_ok⟩

def keyTop8hlrrrl : Hull :=
  (.ray 21875440283001827621 2928515093116 453174142637299)
theorem keyTop8hlrrrl_ok : keyTop8hlrrrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrrrr : Hull :=
  (.fork 859 (.ray 21917875199667764329 2710325853728 483504017232685)
    (.ray 21956122866734600145 2536292032546 469277670524947))
theorem keyTop8hlrrrr_ok : keyTop8hlrrrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hlrrr := Hull.fork 761 keyTop8hlrrrl keyTop8hlrrrr
theorem keyTop8hlrrr_ok : keyTop8hlrrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrrrl_ok, keyTop8hlrrrr_ok⟩

def keyTop8hlrr := Hull.fork 654 keyTop8hlrrl keyTop8hlrrr
theorem keyTop8hlrr_ok : keyTop8hlrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrrl_ok, keyTop8hlrrr_ok⟩

def keyTop8hlr := Hull.fork 350 keyTop8hlrl keyTop8hlrr
theorem keyTop8hlr_ok : keyTop8hlr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hlrl_ok, keyTop8hlrr_ok⟩

def keyTop8hl := Hull.fork 106 keyTop8hll keyTop8hlr
theorem keyTop8hl_ok : keyTop8hl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hll_ok, keyTop8hlr_ok⟩

def keyTop8hrlll : Hull :=
  (.fork 1059 (.ray 21995620487379864920 2373433166904 501165056042708)
    (.ray 22036959292851638125 2221031697248 446801389878398))
theorem keyTop8hrlll_ok : keyTop8hrlll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrllrl : Hull :=
  (.ray 22072690105091831698 2101533002554 353844246399960)
theorem keyTop8hrllrl_ok : keyTop8hrllrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrllrr : Hull :=
  (.fork 1425 (.ray 22117056933890899928 1966590623478 371487258764387)
    (.ray 22155680124777259079 1860781682167 347094740311986))
theorem keyTop8hrllrr_ok : keyTop8hrllrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrllr := Hull.fork 1285 keyTop8hrllrl keyTop8hrllrr
theorem keyTop8hrllr_ok : keyTop8hrllr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrllrl_ok, keyTop8hrllrr_ok⟩

def keyTop8hrll := Hull.fork 1165 keyTop8hrlll keyTop8hrllr
theorem keyTop8hrll_ok : keyTop8hrll.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrlll_ok, keyTop8hrllr_ok⟩

def keyTop8hrlrll : Hull :=
  (.ray 22203495821336416894 1741298282750 377330819011112)
theorem keyTop8hrlrll_ok : keyTop8hrlrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrlrlr : Hull :=
  (.fork 1892 (.ray 22245299179359456782 1647610798632 369206232532497)
    (.ray 22288288305291948108 1558964004422 295471541754867))
theorem keyTop8hrlrlr_ok : keyTop8hrlrlr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrlrl := Hull.fork 1743 keyTop8hrlrll keyTop8hrlrlr
theorem keyTop8hrlrl_ok : keyTop8hrlrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrlrll_ok, keyTop8hrlrlr_ok⟩

def keyTop8hrlrrl : Hull :=
  (.ray 22333285256483112947 1475086694686 309611884132203)
theorem keyTop8hrlrrl_ok : keyTop8hrlrrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrlrrr : Hull :=
  (.fork 2525 (.ray 22379493305918621963 1395722255721 377429569012424)
    (.ray 22428104672667614331 1320627880472 306591662147621))
theorem keyTop8hrlrrr_ok : keyTop8hrlrrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrlrr := Hull.fork 2278 keyTop8hrlrrl keyTop8hrlrrr
theorem keyTop8hrlrr_ok : keyTop8hrlrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrlrrl_ok, keyTop8hrlrrr_ok⟩

def keyTop8hrlr := Hull.fork 2097 keyTop8hrlrl keyTop8hrlrr
theorem keyTop8hrlr_ok : keyTop8hrlr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrlrl_ok, keyTop8hrlrr_ok⟩

def keyTop8hrl := Hull.fork 1565 keyTop8hrll keyTop8hrlr
theorem keyTop8hrl_ok : keyTop8hrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrll_ok, keyTop8hrlr_ok⟩

def keyTop8hrrll : Hull :=
  (.fork 2996 (.ray 22467951340130921147 1263472017884 250774482770816)
    (.ray 22520055199100668220 1195493133519 275627441680473))
theorem keyTop8hrrll_ok : keyTop8hrrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrlrl : Hull :=
  (.ray 22562727132289929255 1143753016357 318179666388854)
theorem keyTop8hrrlrl_ok : keyTop8hrrlrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrlrr : Hull :=
  (.fork 3804 (.ray 22607464169344594308 1094252175732 272312801502641)
    (.ray 22664843937390561765 1035377866631 222557641270688))
theorem keyTop8hrrlrr_ok : keyTop8hrrlrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrlr := Hull.fork 3527 keyTop8hrrlrl keyTop8hrrlrr
theorem keyTop8hrrlr_ok : keyTop8hrrlr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrlrl_ok, keyTop8hrrlrr_ok⟩

def keyTop8hrrl := Hull.fork 3225 keyTop8hrrll keyTop8hrrlr
theorem keyTop8hrrl_ok : keyTop8hrrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrll_ok, keyTop8hrrlr_ok⟩

def keyTop8hrrrll : Hull :=
  (.ray 22712960270242397399 990567427638 222262714709739)
theorem keyTop8hrrrll_ok : keyTop8hrrrll.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrrlr : Hull :=
  (.fork 4885 (.ray 22762175993871415661 947696353496 279787983442661)
    (.ray 22813533404869441099 906680709835 212687709832269))
theorem keyTop8hrrrlr_ok : keyTop8hrrrlr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrrl := Hull.fork 4490 keyTop8hrrrll keyTop8hrrrlr
theorem keyTop8hrrrl_ok : keyTop8hrrrl.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrrll_ok, keyTop8hrrrlr_ok⟩

def keyTop8hrrrrl : Hull :=
  (.ray 22867418448203591741 867440194904 252093431693588)
theorem keyTop8hrrrrl_ok : keyTop8hrrrrl.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrrrr : Hull :=
  (.fork 6762 (.ray 22963854233525838604 802811497314 236426890911501)
    (.ray 23053135759780175505 751261846052 186883384162159))
theorem keyTop8hrrrrr_ok : keyTop8hrrrrr.valid 8 keyTop8g = true := by decide +kernel

def keyTop8hrrrr := Hull.fork 5828 keyTop8hrrrrl keyTop8hrrrrr
theorem keyTop8hrrrr_ok : keyTop8hrrrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrrrl_ok, keyTop8hrrrrr_ok⟩

def keyTop8hrrr := Hull.fork 5368 keyTop8hrrrl keyTop8hrrrr
theorem keyTop8hrrr_ok : keyTop8hrrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrrl_ok, keyTop8hrrrr_ok⟩

def keyTop8hrr := Hull.fork 4195 keyTop8hrrl keyTop8hrrr
theorem keyTop8hrr_ok : keyTop8hrr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrrl_ok, keyTop8hrrr_ok⟩

def keyTop8hr := Hull.fork 2720 keyTop8hrl keyTop8hrr
theorem keyTop8hr_ok : keyTop8hr.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hrl_ok, keyTop8hrr_ok⟩

def keyTop8h := Hull.fork 949 keyTop8hl keyTop8hr
theorem keyTop8h_ok : keyTop8h.valid 8 keyTop8g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop8hl_ok, keyTop8hr_ok⟩

def keyTop8face := curve 8 1 keyTop8f keyTop8h

def keyTop8 := row keyTop8face 7260
theorem keyTop8cdf1 : segment (cdf 8 keyTop8g) keyTop8f 1 1 = true := by decide +kernel
theorem keyTop8mono1 : segment keyTop8face (later keyTop8face) 2500 1 = true := by decide +kernel
theorem keyTop8mono2501 : segment keyTop8face (later keyTop8face) 2500 2501 = true := by decide +kernel
theorem keyTop8mono5001 : segment keyTop8face (later keyTop8face) 2259 5001 = true := by decide +kernel


end
end Next60.Cost.Fraction
