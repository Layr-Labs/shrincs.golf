-- Modified from UnsentTab60 in Yukon 51500e80. Split into smaller kernel checks.
import ShrincsGolfCandidate.Match.Unsent60Bounds

-- Check the large numeric proofs one at a time to bound peak memory.
set_option Elab.async false

namespace Next60.Cost.Fraction
open ShrincsGolfCandidate.Match.Cost Mart Finset
noncomputable section
open ShrincsGolfCandidate.Match (pr pT cnt)
open ShrincsGolfCandidate.Match (Shp BalAt)
open ShrincsGolfCandidate.Match.Weighted (Bound join_bound tip_bound)
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.Match

/-! HT 2. At width three use the dense pair rows up to 80. The
six-bit join above the five-bit one uses the fractional bound. -/
section
set_option maxRecDepth 150000
set_option maxHeartbeats 2000000

def pairT := zeroRow rate 8 62 t0 t0
def fourT := tailRow rate 4 62 59 pairT pairT

def g3T := grid Nat.mul rate 59 fourT fourT
def start3T (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 12687467464839026290216474 + x*(0 + x*(23533297568426897511594308 + x*(0 + x*(2857579913750540595642056 + x*(173819606010260734841671 + x*(26171707488094675371466 + x*(253317003419950670206 + x*(10842749671023078339 + x*(0 + x*(253628099120657))))))))))
  let v := 0 + x*(24303995945098708405410971 + x*(0 + x*(1101735197909437283357867 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(40053291077902295)))))))))
  S + 5007577581543 + (a - v) / d
def hull3T : Hull :=
  (.ray 18453904507164942414 3633080812591 25563526289397)
def out3T := row (curve 3 80 start3T hull3T) 118

theorem hull3T_ok : hull3T.valid 3 g3T = true := by decide +kernel

def g5T := grid Nat.mul rate 118 out3T out3T
def start5T (x : ℕ) :=
  let d := x * (x+1) * (x+2) * (x+3) * (x+7) * (x+18) * (x+42) * (x+128) * (x+240)
  let a := 33938945470204564472377605 + x*(0 + x*(74718154135518143239696840 + x*(0 + x*(8858538779885399320818538 + x*(407202841613643952785662 + x*(67706577353049557678952 + x*(681094159426001319973 + x*(20379041126786248469 + x*(0 + x*(198387518212984))))))))))
  let v := 0 + x*(67904135902038394900427383 + x*(0 + x*(5172331427544872314690308 + x*(0 + x*(0 + x*(0 + x*(0 + x*(0 + x*(24719929921044295)))))))))
  S + 21012531277869 + (a - v) / d
def hull5T : Hull :=
  (.ray 18465834885522826087 1364565950494 44082729411807)
def out5T := row (curve 5 155 start5T hull5T) 204

theorem hull5T_ok : hull5T.valid 5 g5T = true := by decide +kernel

def g6T := grid Nat.mul rate 204 out5T out5T
def start6T (_ : ℕ) := 18474625241158538477
def hull6Tl : Hull :=
  (.fork 7 (.fork 3 (.ray 18475815700668313792 20447557058143 484476257887882)
    (.ray 18477289638798531831 12293366863933 542818706643784))
    (.fork 14 (.ray 18479969944028549877 6840286573795 159163191919474)
    (.fork 26 (.ray 18482108277633403978 4443545885135 131235102522743)
    (.ray 18484449695494588650 3017170654601 138458100249237))))
def hull6Tr : Hull :=
  (.fork 118 (.fork 75 (.ray 18487146726535789693 2094486173512 67918080322853)
    (.ray 18489865309695243365 1519742308537 83454437938695))
    (.fork 183 (.ray 18492851160840056035 1127378705034 45774515691165)
    (.fork 280 (.ray 18495929474063298592 864531507412 36249286823026)
    (.ray 18498846188128576267 700664906372 31911979080566))))
def hull6T := Hull.fork 45 hull6Tl hull6Tr
def out6T := row (curve 6 1 start6T hull6T) 389

theorem hull6Tl_ok : hull6Tl.valid 6 g6T = true := by decide +kernel
theorem hull6Tr_ok : hull6Tr.valid 6 g6T = true := by decide +kernel
theorem hull6T_ok : hull6T.valid 6 g6T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull6Tl_ok, hull6Tr_ok⟩

def g7T := grid Nat.mul rate 389 out6T out6T
def start7T (_ : ℕ) := 18523382325800208331
def hull7Tl : Hull :=
  (.fork 9 (.fork 4 (.ray 18526207337678774050 16911178514645 727552402145871)
    (.ray 18530069584923818178 9102615608332 661919540272884))
    (.fork 17 (.ray 18534468172602389318 5472624078094 309357927617734)
    (.fork 35 (.ray 18539226300638500913 3290220700160 174465072327442)
    (.ray 18544156339117229627 2185183031561 135906731189740))))
def hull7Tr : Hull :=
  (.fork 257 (.fork 100 (.ray 18548781435310361799 1533801473206 81617862524102)
    (.fork 160 (.ray 18555325261066588769 1018666301890 89982637561683)
    (.ray 18560169241143338722 781165290412 53925868792392)))
    (.fork 398 (.ray 18567780634890732219 548307604419 56050136954303)
    (.fork 601 (.ray 18573291570329264805 439491116513 43973867587757)
    (.ray 18582020456069605852 326024302295 29780649305205))))
def hull7T := Hull.fork 55 hull7Tl hull7Tr
def out7T := row (curve 7 1 start7T hull7T) 844

theorem hull7Tl_ok : hull7Tl.valid 7 g7T = true := by decide +kernel
theorem hull7Tr_ok : hull7Tr.valid 7 g7T = true := by decide +kernel
theorem hull7T_ok : hull7T.valid 7 g7T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull7Tl_ok, hull7Tr_ok⟩

def g8T := grid Nat.mul rate 844 out7T out7T
def start8T (_ : ℕ) := 18644441911299865041
def hull8Tll : Hull :=
  (.fork 5 (.ray 18650548927625120459 15271557706167 977778845053235)
    (.fork 11 (.ray 18659373770172983327 7198320280782 1138781448918991)
    (.ray 18668982738378085866 3961237779709 337693245189860)))
def hull8Tlr : Hull :=
  (.fork 79 (.fork 40 (.ray 18676014214830385894 2719598711370 203678246430437)
    (.ray 18688004425584124901 1530072429994 260478197971027))
    (.fork 121 (.ray 18697529069478851265 1062159193484 149085367259276)
    (.ray 18706755993243934629 762216525474 103904218562918)))
def hull8Tl := Hull.fork 22 hull8Tll hull8Tlr
def hull8Trl : Hull :=
  (.fork 288 (.ray 18717487149860048594 565429201133 89781923358626)
    (.fork 482 (.ray 18729252157178698510 405757897435 57081230922578)
    (.ray 18740032515515905928 318115914731 59974321400803)))
def hull8Trr : Hull :=
  (.fork 1467 (.fork 1051 (.ray 18753256319460837358 241264090350 47137895969808)
    (.ray 18765541006879284271 195533973980 34326776514429))
    (.fork 2159 (.ray 18784424309575627521 145051458486 27919229796347)
    (.ray 18798151058240172663 120187432348 26383006563530)))
def hull8Tr := Hull.fork 674 hull8Trl hull8Trr
def hull8T := Hull.fork 214 hull8Tl hull8Tr
def out8T := row (curve 8 1 start8T hull8T) 2275

theorem hull8Tll_ok : hull8Tll.valid 8 g8T = true := by decide +kernel
theorem hull8Tlr_ok : hull8Tlr.valid 8 g8T = true := by decide +kernel
theorem hull8Tl_ok : hull8Tl.valid 8 g8T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Tll_ok, hull8Tlr_ok⟩
theorem hull8Trl_ok : hull8Trl.valid 8 g8T = true := by decide +kernel
theorem hull8Trr_ok : hull8Trr.valid 8 g8T = true := by decide +kernel
theorem hull8Tr_ok : hull8Tr.valid 8 g8T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Trl_ok, hull8Trr_ok⟩
theorem hull8T_ok : hull8T.valid 8 g8T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull8Tl_ok, hull8Tr_ok⟩

def g9T := grid Nat.mul rate 2275 out8T out8T
def start9T (_ : ℕ) := 18937959245020685830
def hull9Tlll : Hull :=
  (.fork 3 (.ray 18948645562762256018 17175196436473 1381181408610308)
    (.ray 18960747432165482396 8461831540952 1411011480556829))
def hull9Tllrl : Hull :=
  (.ray 18973635449608779978 5259021106127 1053383183509231)
def hull9Tllrr : Hull :=
  (.fork 26 (.ray 18988309512193241156 3232523896200 539857398563784)
    (.ray 19006128357370485807 1900919565374 231206685559469))
def hull9Tllr := Hull.fork 14 hull9Tllrl hull9Tllrr
def hull9Tll := Hull.fork 8 hull9Tlll hull9Tllr
def hull9Tlrl : Hull :=
  (.fork 84 (.ray 19018104603692829293 1394632897605 301431657797402)
    (.ray 19039726139033973276 886151263250 346754121464662))
def hull9Tlrrl : Hull :=
  (.ray 19056642616959891018 642984223795 168424580378976)
def hull9Tlrrr : Hull :=
  (.fork 309 (.ray 19073682134507596846 461412191319 105625199402257)
    (.ray 19089399550970934093 361749117484 116782595405927))
def hull9Tlrr := Hull.fork 183 hull9Tlrrl hull9Tlrrr
def hull9Tlr := Hull.fork 135 hull9Tlrl hull9Tlrr
def hull9Tl := Hull.fork 47 hull9Tll hull9Tlr
def hull9Trll : Hull :=
  (.fork 715 (.ray 19114324417820355036 256739398751 62447947284199)
    (.ray 19132118734771878028 208076033372 59209014570362))
def hull9Trlrl : Hull :=
  (.ray 19157089191149399606 156072232139 42581882279612)
def hull9Trlrr : Hull :=
  (.fork 2026 (.ray 19176245756527874707 129319077777 55009415016423)
    (.ray 19205228965304188773 101386706160 33426004437321))
def hull9Trlr := Hull.fork 1400 hull9Trlrl hull9Trlrr
def hull9Trl := Hull.fork 938 hull9Trll hull9Trlr
def hull9Trrl : Hull :=
  (.fork 3687 (.ray 19226252404112216038 85886595511 31099110546138)
    (.ray 19251037853659042736 72756158749 31778056129560))
def hull9Trrrl : Hull :=
  (.ray 19282065797207017674 58965678776 22473504512037)
def hull9Trrrr : Hull :=
  (.fork 7909 (.ray 19306213017658354528 51068263785 21421619009075)
    (.ray 19331917517992698396 44720493987 21021051878041))
def hull9Trrr := Hull.fork 5972 hull9Trrrl hull9Trrrr
def hull9Trr := Hull.fork 4394 hull9Trrl hull9Trrr
def hull9Tr := Hull.fork 2649 hull9Trl hull9Trr
def hull9T := Hull.fork 463 hull9Tl hull9Tr
def out9T := row (curve 9 1 start9T hull9T) 9148

theorem hull9Tlll_ok : hull9Tlll.valid 9 g9T = true := by decide +kernel
theorem hull9Tllrl_ok : hull9Tllrl.valid 9 g9T = true := by decide +kernel
theorem hull9Tllrr_ok : hull9Tllrr.valid 9 g9T = true := by decide +kernel
theorem hull9Tllr_ok : hull9Tllr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tllrl_ok, hull9Tllrr_ok⟩
theorem hull9Tll_ok : hull9Tll.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tlll_ok, hull9Tllr_ok⟩
theorem hull9Tlrl_ok : hull9Tlrl.valid 9 g9T = true := by decide +kernel
theorem hull9Tlrrl_ok : hull9Tlrrl.valid 9 g9T = true := by decide +kernel
theorem hull9Tlrrr_ok : hull9Tlrrr.valid 9 g9T = true := by decide +kernel
theorem hull9Tlrr_ok : hull9Tlrr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tlrrl_ok, hull9Tlrrr_ok⟩
theorem hull9Tlr_ok : hull9Tlr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tlrl_ok, hull9Tlrr_ok⟩
theorem hull9Tl_ok : hull9Tl.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tll_ok, hull9Tlr_ok⟩
theorem hull9Trll_ok : hull9Trll.valid 9 g9T = true := by decide +kernel
theorem hull9Trlrl_ok : hull9Trlrl.valid 9 g9T = true := by decide +kernel
theorem hull9Trlrr_ok : hull9Trlrr.valid 9 g9T = true := by decide +kernel
theorem hull9Trlr_ok : hull9Trlr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trlrl_ok, hull9Trlrr_ok⟩
theorem hull9Trl_ok : hull9Trl.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trll_ok, hull9Trlr_ok⟩
theorem hull9Trrl_ok : hull9Trrl.valid 9 g9T = true := by decide +kernel
theorem hull9Trrrl_ok : hull9Trrrl.valid 9 g9T = true := by decide +kernel
theorem hull9Trrrr_ok : hull9Trrrr.valid 9 g9T = true := by decide +kernel
theorem hull9Trrr_ok : hull9Trrr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trrrl_ok, hull9Trrrr_ok⟩
theorem hull9Trr_ok : hull9Trr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trrl_ok, hull9Trrr_ok⟩
theorem hull9Tr_ok : hull9Tr.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Trl_ok, hull9Trr_ok⟩
theorem hull9T_ok : hull9T.valid 9 g9T = true :=
  Bool.and_eq_true_iff.mpr ⟨hull9Tl_ok, hull9Tr_ok⟩

theorem start3Ta : segment (cdf 3 g3T) start3T 40 1 = true := by decide +kernel
theorem start3Tb : segment (cdf 3 g3T) start3T 40 41 = true := by decide +kernel
theorem start5Ta : segment (cdf 5 g5T) start5T 40 1 = true := by decide +kernel
theorem start5Tb : segment (cdf 5 g5T) start5T 40 41 = true := by decide +kernel
theorem start5Tc : segment (cdf 5 g5T) start5T 40 81 = true := by decide +kernel
theorem start5Td : segment (cdf 5 g5T) start5T 35 121 = true := by decide +kernel
theorem start6T_ok : segment (cdf 6 g6T) start6T 1 1 = true := by decide +kernel
theorem start7T_ok : segment (cdf 7 g7T) start7T 1 1 = true := by decide +kernel
theorem start8T_ok : segment (cdf 8 g8T) start8T 1 1 = true := by decide +kernel
theorem start9T_ok : segment (cdf 9 g9T) start9T 1 1 = true := by decide +kernel

def faceT := curve 9 1 start9T hull9T
def stepT (s : ℕ) := 9 + s/200

theorem monoTa : segment faceT (later faceT) 3100 1 = true := by decide +kernel
theorem monoTb : segment faceT (later faceT) 3100 3101 = true := by decide +kernel
theorem monoTc : segment faceT (later faceT) 2947 6201 = true := by decide +kernel

theorem majorT : Major 9148 out9T faceT := by
  refine major_row (by decide) ?_
  intro j hj hu
  by_cases a : j < 3101
  · exact segment_ok monoTa j hj a
  by_cases b : j < 6201
  · exact segment_ok monoTb j (by omega) b
  · exact segment_ok monoTc j (by omega) hu

theorem rootHT2 : sparseTest rate (2*9148) faceT faceT stepT
    (tilt (params 2)) 454 (params 2).R0 = true := by decide +kernel

def half2 := double 9 9148 (double 8 2275 (double 7 844 (double 6 389
  (double 5 204 (double 3 118 (double 4 59 (double 0 62 (.tip 8))))))))

theorem shape2 : tr 2 = .join 6 (mT 2) half2 half2 := by rfl


theorem half2_bd {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V]
    [Nonempty V] {π : V → N} {res : ∀ b, N → Fin (2 ^ b)} {z : ℝ}
    (hz : 1 ≤ z) (lo : (18446798701602677371 : ℕ) ≤ z * S) (hu : z * S ≤ rate)
    (bal : BalAt π res half2) :
    Tb out9T ∧ Bd π res z half2 out9T ∧ RootPay (params 2) z out9T out9T := by
  have b8 := bal.2.1
  have b7 := b8.2.1
  have b6 := b7.2.1
  have b5 := b6.2.1
  have b3 := b5.2.1
  have b4 := b3.2.1
  have b0 := b4.2.1
  have tip : Bd π res z (.tip 8) t0 := by
    intro j hj
    rw [ShrincsGolfCandidate.Match.Mo_tip, t0_get j (le_trans hj (by decide)), div_self S_pos.ne']
  have len : 8 < t0.length := by rw [t0,List.length_replicate]; decide
  have a : Bounds 0 8 62 z t0 t0 pairT :=
    zeroRow_ok hz hu t0_tb t0_tb (by decide) len len
  have d : Bounds 4 62 59 z pairT pairT fourT :=
    tail_ok hz hu a.1 a.1 (by decide) a.2.1 a.2.1
  have e : Bounds 3 59 118 z fourT fourT out3T := by
    refine curve_ok hz hu d.1 d.1 (by decide) d.2.1 d.2.1 hull3T_ok ?_
    intro i hi he
    by_cases small : i < 41
    · exact segment_ok start3Ta i hi small
    · exact segment_ok start3Tb i (by omega) (by omega)
  have f : Bounds 5 118 204 z out3T out3T out5T := by
    refine curve_ok hz hu e.1 e.1 (by decide) e.2.1 e.2.1 hull5T_ok ?_
    intro i hi he
    by_cases small : i < 41
    · exact segment_ok start5Ta i hi small
    by_cases med : i < 81
    · exact segment_ok start5Tb i (by omega) med
    by_cases big : i < 121
    · exact segment_ok start5Tc i (by omega) big
    · exact segment_ok start5Td i (by omega) (by omega)
  have p : Bounds 6 204 389 z out5T out5T out6T :=
    curve_ok hz hu f.1 f.1 (by decide) f.2.1 f.2.1 hull6T_ok
      (fun i a b => segment_ok start6T_ok i a (by omega))
  have q : Bounds 7 389 844 z out6T out6T out7T :=
    curve_ok hz hu p.1 p.1 (by decide) p.2.1 p.2.1 hull7T_ok
      (fun i a b => segment_ok start7T_ok i a (by omega))
  have r : Bounds 8 844 2275 z out7T out7T out8T :=
    curve_ok hz hu q.1 q.1 (by decide) q.2.1 q.2.1 hull8T_ok
      (fun i a b => segment_ok start8T_ok i a (by omega))
  have u : Bounds 9 2275 9148 z out8T out8T out9T :=
    curve_ok hz hu r.1 r.1 (by decide) r.2.1 r.2.1 hull9T_ok
      (fun i a b => segment_ok start9T_ok i a (by omega))
  have pa := a.join hz t0_tb t0_tb len len rfl rfl b0 tip tip
  have pd := d.join hz a.1 a.1 a.2.1 a.2.1 rfl rfl b4 pa pa
  have pe := e.join hz d.1 d.1 d.2.1 d.2.1 rfl rfl b3 pd pd
  have pf := f.join hz e.1 e.1 e.2.1 e.2.1 rfl rfl b5 pe pe
  have pp := p.join hz f.1 f.1 f.2.1 f.2.1 rfl rfl b6 pf pf
  have pq := q.join hz p.1 p.1 p.2.1 p.2.1 rfl rfl b7 pp pp
  have pr := r.join hz q.1 q.1 q.2.1 q.2.1 rfl rfl b8 pq pq
  exact ⟨u.1,u.join hz r.1 r.1 r.2.1 r.2.1 rfl rfl bal pr pr,
    sparse_pay (params_ok 2 (by decide)).1 hz lo hu majorT majorT
      (by decide) (by decide) u.1.1 u.1.1 u.2.1 u.2.1 rootHT2⟩
end

end
end Next60.Cost.Fraction
