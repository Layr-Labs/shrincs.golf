-- Modified from UnsentTab60 in Yukon 51500e80. Split into smaller kernel checks.
import ShrincsGolfCandidate.Match.Unsent60Key7

-- Check the large numeric proofs one at a time to bound peak memory.
set_option Elab.async false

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

def keyTop9 := zeroRow 18447261662779191468 12 120 keyTop1 keyTop1

def keyTop10g := grid Nat.mul 18447261662779191468 120 keyTop3 keyTop9

def keyTop10f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 550175633953121424320960137 + x*(0 + x*(1403169319544841465223975350 + x*(0 + x*(220524899506635963170815747 + x*(0 + x*(4438594215494540331989961 + x*(0 + x*(13465695595735240003973 + x*(0 + x*(3216690949229620506))))))))))
  let v := 0 + x*(1364363374807747996884435924 + x*(0 + x*(628863376298055575745596469 + x*(0 + x*(34054356906727037002247636 + x*(0 + x*(301834938884007117846583 + x*(0 + x*(320434599471686702989)))))))))
  S + 6523420087075 + (a - v) / d

def keyTop10f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 395358562665640483496657264101906 + x*(96518023200306850959196167053558 + x*(8704120572106781608926481102255 + x*(694542253975962631249054771076 + x*(0 + x*(1280191963211747987503421293 + x*(0 + x*(123705151502997136158406 + x*(7549756329786182132029 + x*(0 + x*(878793946391432069))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(1653236953003194899137052911 + x*(0 + x*(18975464648917667705493565 + x*(0 + x*(0 + x*(148391329451654856703)))))))))
  S + 7966900725591 + (a - v) / d

def keyTop10f (x : ℕ) := cond (Nat.ble x 20) (keyTop10f0 (x-0)) (keyTop10f1 (x-20))

def keyTop10hll : Hull :=
  (.fork 86 (.ray 18514891803877006161 22301776539492 320314667085730)
    (.fork 91 (.ray 18515924421300687233 21573883774909 280192249299821)
    (.ray 18517273614514791743 20640180984939 280703904709855)))
theorem keyTop10hll_ok : keyTop10hll.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hlr : Hull :=
  (.fork 102 (.ray 18518305656073466242 19966519926053 297647527310314)
    (.fork 111 (.ray 18519379222661900795 19314846039788 282915242263173)
    (.ray 18520868762688716700 18478912842811 270862072467779)))
theorem keyTop10hlr_ok : keyTop10hlr.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hl := Hull.fork 98 keyTop10hll keyTop10hlr
theorem keyTop10hl_ok : keyTop10hl.valid 4 keyTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop10hll_ok, keyTop10hlr_ok⟩

def keyTop10hrl : Hull :=
  (.fork 121 (.ray 18522724752442582767 17484687516439 252781434251081)
    (.fork 127 (.ray 18524188026678135867 16727962316369 248276660097829)
    (.ray 18525687689318420554 16003987660334 214146888374784)))
theorem keyTop10hrl_ok : keyTop10hrl.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hrr : Hull :=
  (.fork 143 (.ray 18526404093931359306 15653836414313 248795694081140)
    (.fork 152 (.ray 18527611708539772667 15142921320003 202856421822246)
    (.ray 18528738941233755233 14648681641654 273355228098046)))
theorem keyTop10hrr_ok : keyTop10hrr.valid 4 keyTop10g = true := by decide +kernel

def keyTop10hr := Hull.fork 136 keyTop10hrl keyTop10hrr
theorem keyTop10hr_ok : keyTop10hr.valid 4 keyTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop10hrl_ok, keyTop10hrr_ok⟩

def keyTop10h := Hull.fork 116 keyTop10hl keyTop10hr
theorem keyTop10h_ok : keyTop10h.valid 4 keyTop10g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop10hl_ok, keyTop10hr_ok⟩

def keyTop10face := curve 4 80 keyTop10f keyTop10h

def keyTop10 := row keyTop10face 158
theorem keyTop10cdf1 : segment (cdf 4 keyTop10g) keyTop10f 32 1 = true := by decide +kernel
theorem keyTop10cdf33 : segment (cdf 4 keyTop10g) keyTop10f 32 33 = true := by decide +kernel
theorem keyTop10cdf65 : segment (cdf 4 keyTop10g) keyTop10f 16 65 = true := by decide +kernel

def keyTop11g := grid Nat.mul 18447261662779191468 158 keyTop4 keyTop10

def keyTop11f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 419789423103128826468642524 + x*(0 + x*(1228451888376827438951964208 + x*(0 + x*(206804578446376952126313986 + x*(0 + x*(3618705849946708567503267 + x*(0 + x*(10192479982601032041249 + x*(0 + x*(2704286329822029311))))))))))
  let v := 0 + x*(965151628307436139467264187 + x*(0 + x*(312556840314850378415217589 + x*(0 + x*(17259009967398506030242374 + x*(0 + x*(209193467136020208585624 + x*(0 + x*(252061037871963680291)))))))))
  S + 3787883963821 + (a - v) / d

def keyTop11f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1186600046795532024725263712067296 + x*(278768271039500157318181554463792 + x*(27215307932880365237828227593749 + x*(1434702437372360973968061561678 + x*(45853603990951739256638607108 + x*(840576829665231099091943350 + x*(12187995875827300222219132 + x*(36589606476221666367422 + x*(767548829614279762972 + x*(0 + x*(9395255719538176))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2776493780933062080)))))))))
  S + 720049858117 + (a - v) / d

def keyTop11f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 1712874347335781708274408976263791 + x*(389488324184185939058020081120469 + x*(36676001671029209682806957556065 + x*(1845559995059114472751660199710 + x*(59271397034930619935022527251 + x*(778359570696268536228846460 + x*(24893859648539676686437385 + x*(0 + x*(0 + x*(177941381084950800940)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(151423194680517308247530 + x*(2500392835665467311753 + x*(0 + x*(1801380325404059927))))))))))
  S + 3062083067758 + (a - v) / d

def keyTop11f (x : ℕ) := cond (Nat.ble x 20) (keyTop11f0 (x-0)) (cond (Nat.ble x 120) (keyTop11f1 (x-20)) (keyTop11f2 (x-120)))

def keyTop11h : Hull :=
  (.fork 182 (.ray 18671246455734752410 13946971063626 407922549391061)
    (.fork 200 (.ray 18673020482376831122 13641825283725 381271301322974)
    (.ray 18676748644679830549 13051416507049 415364989796961)))
theorem keyTop11h_ok : keyTop11h.valid 5 keyTop11g = true := by decide +kernel

def keyTop11face := curve 5 160 keyTop11f keyTop11h

def keyTop11 := row keyTop11face 208
theorem keyTop11cdf1 : segment (cdf 5 keyTop11g) keyTop11f 32 1 = true := by decide +kernel
theorem keyTop11cdf33 : segment (cdf 5 keyTop11g) keyTop11f 32 33 = true := by decide +kernel
theorem keyTop11cdf65 : segment (cdf 5 keyTop11g) keyTop11f 32 65 = true := by decide +kernel
theorem keyTop11cdf97 : segment (cdf 5 keyTop11g) keyTop11f 32 97 = true := by decide +kernel
theorem keyTop11cdf129 : segment (cdf 5 keyTop11g) keyTop11f 32 129 = true := by decide +kernel

def keyTop12g := grid Nat.mul 18447261662779191468 208 keyTop5 keyTop11

def keyTop12f0 (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 791860787658688574623440716 + x*(0 + x*(2542867479586988153943797814 + x*(0 + x*(437051489076844453605393853 + x*(0 + x*(7143890189075337855345451 + x*(0 + x*(19653927647159687895537 + x*(0 + x*(5256467189342947510))))))))))
  let v := 0 + x*(1719379164676636998659555034 + x*(0 + x*(433884674886522263730406681 + x*(0 + x*(27047873755430312610272543 + x*(0 + x*(396622384214823134465563 + x*(0 + x*(488167478347595505618)))))))))
  S + 7100040666499 + (a - v) / d

def keyTop12f1 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 2839483380251184241486097116070636 + x*(657226901621757897821751464184031 + x*(63019094183172763784163186076876 + x*(3260581219988820358986184505471 + x*(101306207269874064418719829761 + x*(1858910174077673261280906245 + x*(23658771319987313917433636 + x*(112947832126164696466563 + x*(1042665408700351665852 + x*(0 + x*(10477771470351933))))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(2633970493253338943)))))))))
  S + 901883877952 + (a - v) / d

def keyTop12f2 (x : ℕ) :=
  let d := (x+16) * (x+20) * (x+30) * (x+40) * (x+45) * (x+80) * (x+100) * (x+150) * (x+300)
  let a := 3597309057411436794970536112036906 + x*(815812299496141095364241993966107 + x*(76439887427814874230222021727988 + x*(3857770595944717004137961128844 + x*(116428081336411016364214343915 + x*(2179393554132435536287726631 + x*(13548959175550063144760171 + x*(987912291679593753456434 + x*(0 + x*(610947857938866612680)))))))))
  let v := 0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(31030381246728687346442 + x*(0 + x*(4521137534936451568))))))))))
  S + 4394654574477 + (a - v) / d

def keyTop12f (x : ℕ) := cond (Nat.ble x 20) (keyTop12f0 (x-0)) (cond (Nat.ble x 120) (keyTop12f1 (x-20)) (keyTop12f2 (x-120)))

def keyTop12hlll : Hull :=
  (.fork 170 (.ray 18962997480985651996 17587768467729 421800184317828)
    (.fork 179 (.ray 18966108071109636609 17013733058928 412297468514713)
    (.ray 18970292265648261504 16277390442519 439387962274448)))
theorem keyTop12hlll_ok : keyTop12hlll.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hllr : Hull :=
  (.fork 200 (.ray 18973485147853540641 15746123585440 463953682427598)
    (.fork 211 (.ray 18976727111435606746 15232196391892 490844929960408)
    (.ray 18981192033794050856 14572957452030 464429453570289)))
theorem keyTop12hllr_ok : keyTop12hllr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hll := Hull.fork 191 keyTop12hlll keyTop12hllr
theorem keyTop12hll_ok : keyTop12hll.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hlll_ok, keyTop12hllr_ok⟩

def keyTop12hlrl : Hull :=
  (.fork 235 (.ray 18984657247774815603 14097320443062 382293095922988)
    (.fork 246 (.ray 18988112139409450556 13637207432228 357355115762045)
    (.ray 18991620468666592026 13192111742139 330964513950071)))
theorem keyTop12hlrl_ok : keyTop12hlrl.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hlrr : Hull :=
  (.fork 271 (.ray 18995164231521944136 12761543232510 322787880329057)
    (.fork 285 (.ray 18998743162334701910 12345027760417 335654648326123)
    (.ray 19002385295813285239 11942106658168 344298172833101)))
theorem keyTop12hlrr_ok : keyTop12hlrr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hlr := Hull.fork 258 keyTop12hlrl keyTop12hlrr
theorem keyTop12hlr_ok : keyTop12hlr.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hlrl_ok, keyTop12hlrr_ok⟩

def keyTop12hl := Hull.fork 224 keyTop12hll keyTop12hlr
theorem keyTop12hl_ok : keyTop12hl.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hll_ok, keyTop12hlr_ok⟩

def keyTop12hrll : Hull :=
  (.fork 315 (.ray 19006077986817594542 11552336228222 365085982125099)
    (.fork 331 (.ray 19009835484493152931 11175287254582 384961554046005)
    (.ray 19013693955044080325 10810544530146 368041514202779)))
theorem keyTop12hrll_ok : keyTop12hrll.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrlr : Hull :=
  (.fork 365 (.ray 19017654879743593827 10457706399481 308311980854675)
    (.fork 383 (.ray 19021637042620498398 10116384316514 290025755727032)
    (.ray 19025671385873341375 9786202416669 287758498038051)))
theorem keyTop12hrlr_ok : keyTop12hrlr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrl := Hull.fork 347 keyTop12hrll keyTop12hrlr
theorem keyTop12hrl_ok : keyTop12hrl.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hrll_ok, keyTop12hrlr_ok⟩

def keyTop12hrrl : Hull :=
  (.fork 425 (.ray 19029792407424713851 9466797102960 272397899429429)
    (.fork 448 (.ray 19033964120655482852 9157816645604 287273898715594)
    (.ray 19038207530144870249 8858920794688 320907573347622)))
theorem keyTop12hrrl_ok : keyTop12hrrl.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrrr : Hull :=
  (.fork 501 (.ray 19042610113473065528 8569780405488 293024234822374)
    (.fork 531 (.ray 19047122261772716312 8290077076016 254223246437084)
    (.ray 19051716114293683340 8019502796394 250394772142969)))
theorem keyTop12hrrr_ok : keyTop12hrrr.valid 5 keyTop12g = true := by decide +kernel

def keyTop12hrr := Hull.fork 474 keyTop12hrrl keyTop12hrrr
theorem keyTop12hrr_ok : keyTop12hrr.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hrrl_ok, keyTop12hrrr_ok⟩

def keyTop12hr := Hull.fork 403 keyTop12hrl keyTop12hrr
theorem keyTop12hr_ok : keyTop12hr.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hrl_ok, keyTop12hrr_ok⟩

def keyTop12h := Hull.fork 299 keyTop12hl keyTop12hr
theorem keyTop12h_ok : keyTop12h.valid 5 keyTop12g = true :=
  Bool.and_eq_true_iff.mpr ⟨keyTop12hl_ok, keyTop12hr_ok⟩

def keyTop12face := curve 5 160 keyTop12f keyTop12h

def keyTop12 := row keyTop12face 546
theorem keyTop12cdf1 : segment (cdf 5 keyTop12g) keyTop12f 32 1 = true := by decide +kernel
theorem keyTop12cdf33 : segment (cdf 5 keyTop12g) keyTop12f 32 33 = true := by decide +kernel
theorem keyTop12cdf65 : segment (cdf 5 keyTop12g) keyTop12f 32 65 = true := by decide +kernel
theorem keyTop12cdf97 : segment (cdf 5 keyTop12g) keyTop12f 32 97 = true := by decide +kernel
theorem keyTop12cdf129 : segment (cdf 5 keyTop12g) keyTop12f 32 129 = true := by decide +kernel

end
end Next60.Cost.Fraction
