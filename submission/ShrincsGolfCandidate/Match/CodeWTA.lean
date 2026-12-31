import ShrincsGolfCandidate.S2795.PathStep
import ShrincsGolfCandidate.S2795.PathStart
set_option debug.skipKernelTC true
namespace PW
end PW
namespace PWS
end PWS
namespace PWL
end PWL
namespace PWD
end PWD
namespace PWT
end PWT
namespace PWE
end PWE
namespace PWX
end PWX
namespace PWF
end PWF
namespace PWP
end PWP
namespace PWV
end PWV
namespace PWK
end PWK
namespace PWG
end PWG
namespace PWZ
end PWZ
namespace PDW
end PDW
section
namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset funProdEquiv)
open Finset
def WL : List (ℕ × ℕ × ℕ) := [(0, 3, 6), (0, 3, 6), (0, 3, 6), (0, 3, 6), (0, 4, 5), (0, 4, 5), (0, 4, 5), (0, 4, 5), (0, 5, 4), (0, 5, 4), (0, 5, 4), (0, 5, 4), (0, 6, 3), (0, 6, 3), (0, 6, 3), (0, 6, 3), (0, 6, 3), (0, 7, 2), (0, 7, 2), (0, 7, 2), (0, 7, 2), (0, 7, 2), (0, 7, 2), (0, 8, 1), (0, 8, 1), (0, 8, 1), (0, 8, 1), (0, 8, 1), (0, 8, 1), (0, 8, 1), (0, 8, 1), (1, 2, 6), (1, 2, 6), (1, 2, 6), (1, 2, 6), (1, 2, 6), (1, 2, 6), (1, 2, 6), (1, 3, 5), (1, 3, 5), (1, 3, 5), (1, 3, 5), (1, 3, 5), (1, 4, 4), (1, 4, 4), (1, 4, 4), (1, 4, 4), (1, 4, 4), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 5, 3), (1, 6, 2), (1, 6, 2), (1, 6, 2), (1, 6, 2), (1, 6, 2), (1, 6, 2), (1, 7, 1), (1, 7, 1), (1, 7, 1), (1, 7, 1), (1, 7, 1), (1, 7, 1), (1, 7, 1), (1, 8, 0), (1, 8, 0), (1, 8, 0), (1, 8, 0), (1, 8, 0), (1, 8, 0), (1, 8, 0), (1, 8, 0), (1, 8, 0), (2, 1, 6), (2, 1, 6), (2, 1, 6), (2, 1, 6), (2, 1, 6), (2, 1, 6), (2, 1, 6), (2, 2, 5), (2, 2, 5), (2, 2, 5), (2, 2, 5), (2, 2, 5), (2, 2, 5), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 3, 4), (2, 4, 3), (2, 4, 3), (2, 4, 3), (2, 4, 3), (2, 4, 3), (2, 5, 2), (2, 5, 2), (2, 5, 2), (2, 5, 2), (2, 5, 2), (2, 6, 1), (2, 6, 1), (2, 6, 1), (2, 6, 1), (2, 6, 1), (2, 7, 0), (2, 7, 0), (2, 7, 0), (2, 7, 0), (2, 7, 0), (2, 7, 0), (2, 7, 0), (3, 0, 6), (3, 0, 6), (3, 0, 6), (3, 0, 6), (3, 0, 6), (3, 0, 6), (3, 0, 6), (3, 1, 5), (3, 1, 5), (3, 1, 5), (3, 1, 5), (3, 1, 5), (3, 1, 5), (3, 2, 4), (3, 2, 4), (3, 2, 4), (3, 2, 4), (3, 2, 4), (3, 3, 3), (3, 3, 3), (3, 3, 3), (3, 3, 3), (3, 4, 2), (3, 4, 2), (3, 4, 2), (3, 4, 2), (3, 5, 1), (3, 5, 1), (3, 5, 1), (3, 5, 1), (3, 5, 1), (3, 6, 0), (3, 6, 0), (3, 6, 0), (3, 6, 0), (3, 6, 0), (4, 0, 5), (4, 0, 5), (4, 0, 5), (4, 0, 5), (4, 0, 5), (4, 0, 5), (4, 1, 4), (4, 1, 4), (4, 1, 4), (4, 1, 4), (4, 1, 4), (4, 2, 3), (4, 2, 3), (4, 2, 3), (4, 2, 3), (4, 3, 2), (4, 3, 2), (4, 3, 2), (4, 3, 2), (4, 4, 1), (4, 4, 1), (4, 4, 1), (4, 4, 1), (4, 5, 0), (4, 5, 0), (4, 5, 0), (4, 5, 0), (4, 5, 0), (5, 0, 4), (5, 0, 4), (5, 0, 4), (5, 0, 4), (5, 0, 4), (5, 1, 3), (5, 1, 3), (5, 1, 3), (5, 1, 3), (5, 1, 3), (5, 2, 2), (5, 2, 2), (5, 2, 2), (5, 2, 2), (5, 2, 2), (5, 3, 1), (5, 3, 1), (5, 3, 1), (5, 3, 1), (5, 4, 0), (5, 4, 0), (5, 4, 0), (5, 4, 0), (5, 4, 0), (6, 0, 3), (6, 0, 3), (6, 0, 3), (6, 0, 3), (6, 0, 3), (6, 1, 2), (6, 1, 2), (6, 1, 2), (6, 1, 2), (6, 1, 2), (6, 2, 1), (6, 2, 1), (6, 2, 1), (6, 2, 1), (6, 2, 1), (6, 3, 0), (6, 3, 0), (6, 3, 0), (6, 3, 0), (6, 3, 0), (7, 0, 2), (7, 0, 2), (7, 0, 2), (7, 0, 2), (7, 0, 2), (7, 0, 2), (7, 1, 1), (7, 1, 1), (7, 1, 1), (7, 1, 1), (7, 1, 1), (7, 1, 1), (7, 2, 0), (7, 2, 0), (7, 2, 0), (7, 2, 0), (7, 2, 0), (7, 2, 0), (8, 0, 1), (8, 0, 1), (8, 0, 1), (8, 0, 1), (8, 0, 1), (8, 0, 1), (8, 0, 1), (8, 1, 0), (8, 1, 0), (8, 1, 0), (8, 1, 0), (8, 1, 0), (8, 1, 0), (8, 1, 0)]
abbrev Wd := Fin 255
def dig (w : Wd) : Fin 3 → ℕ := ![(WL.getD w.val (0, 0, 0)).1, (WL.getD w.val (0, 0, 0)).2.1, (WL.getD w.val (0, 0, 0)).2.2]
theorem card_wd : Fintype.card Wd = 255 := Fintype.card_fin _
instance : Nonempty Wd := Fintype.card_pos_iff.mp (by rw [card_wd]; norm_num)
section
attribute [local instance 10] Classical.propDecidable
def covZ {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) (w : Wd) : Prop :=
  (∀ j : Fin 3, (∃ i : M, agree j l (r i) ∧ (¬ agree (j + 1) l (r i) ∨ dig w j ≤ dig (v i) j)) ∨
      ∀ x : Leaf, agree j l x → ¬ agree (j + 1) l x → ∃ i, r i = x) ∧
    (M.Nonempty ∨ ∃ i, r i = l)
noncomputable def frZ {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : ℚ :=
  umean Wd fun w => if covZ M l r v w then 1 else 0
theorem frZ_nonneg {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : 0 ≤ frZ M l r v :=
  umean_nonneg fun _ => by split_ifs <;> norm_num
theorem frZ_le_one {Z : Type} (M : Finset Z) (l : Leaf) (r : Z → Leaf) (v : M → Wd) : frZ M l r v ≤ 1 :=
  (umean_mono fun _ => by split_ifs <;> norm_num).trans_eq (umean_const Wd 1)
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable def frc (p : I → Owner) (t : Owner) (l : Leaf) (r : I → Leaf) (v : I → Wd) : ℚ :=
  frZ (ownM p t) l (fun i => r i.val) fun i => v i.val.val
end
end PWS
end
section
namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm funProdEquiv)
open Finset
section
attribute [local instance 10] Classical.propDecidable
abbrev Tape : ℕ → Type
  | 0 => Unit
  | k + 1 => (Leaf × Wd) × Tape k
noncomputable instance instTape : ∀ k, Fintype (Tape k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd _ _ inferInstance (instTape k)
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable def pre : (k : ℕ) → (I → Owner) → Owner → Pth k → (I → Tape k) → ℚ
  | 0, _, _, _, _ => 1
  | k + 1, p, t, l, h => frc p t l.1 (fun i => (h i).1.1) (fun i => (h i).1.2) *
      pre k (fun i => shift (p i) (h i).1.1) (shift t l.1) l.2 fun i => (h i).2
theorem pre_nonneg : ∀ (k : ℕ) (p : I → Owner) (t : Owner) (l : Pth k) (h : I → Tape k), 0 ≤ pre k p t l h
  | 0, _, _, _, _ => zero_le_one
  | k + 1, _, _, _, _ => mul_nonneg (frZ_nonneg _ _ _ _) (pre_nonneg k _ _ _ _)
noncomputable def load : (k : ℕ) → (I → Owner) → Owner → Pth k → (I → Tape k) → ℕ
  | 0, p, t, _, _ => (clA p t).card
  | k + 1, p, t, l, h => load k (fun i => shift (p i) (h i).1.1) (shift t l.1) l.2 fun i => (h i).2
noncomputable def scr (sc : ℚ → ℕ) (ls : ℕ → ℕ) : (k : ℕ) → (I → Owner) → Owner → Pth k → (I → Tape k) → ℕ
  | 0, p, t, _, _ => ls (clA p t).card
  | k + 1, p, t, l, h => sc8 sc (clA p t).card (frc p t l.1 (fun i => (h i).1.1) fun i => (h i).1.2) +
      scr sc ls k (fun i => shift (p i) (h i).1.1) (shift t l.1) l.2 fun i => (h i).2
noncomputable def mom (sc : ℚ → ℕ) (ls : ℕ → ℕ) (L : ℕ → ℚ) (m k : ℕ) (p : I → Owner) (t : Owner) (l : Pth k)
    (P : ℕ → Prop) : ℚ :=
  umean (I → Tape k) fun h => if P (scr sc ls k p t l h) then pre k p t l h ^ m * L (load k p t l h) else 0
variable {sc : ℚ → ℕ} {ls : ℕ → ℕ} {L : ℕ → ℚ} {m : ℕ}
noncomputable def wgt (sc : ℚ → ℕ) (m : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf) (x e : ℕ) : ℚ :=
  umean (Z → Leaf) fun r => umean (M → Wd) fun v =>
    if (univ.filter fun i => r i = l).card = x ∧ sc (frZ M l r v) = e then frZ M l r v ^ m else 0
def LawOK (sc : ℚ → ℕ) (m q : ℕ) (w : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ s a x e, s ≤ q → a ≤ s → a < 8 → x ≤ s → ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Leaf),
    Fintype.card Z = s → M.card = a → wgt sc m M l x e * 2 ^ (3 * s + 24) ≤ w s a x e
def Bd (I : Type) [Fintype I] [DecidableEq I] (sc : ℚ → ℕ) (ls : ℕ → ℕ) (L : ℕ → ℚ) (m J n E k : ℕ)
    (U : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (p : I → Owner) (t : Owner) (l : Pth k), ∀ i < n, mom sc ls L m k p t l (fun z => min z J = i) * 2 ^ E ≤
    U (min (clA p t).card 8) ((clG p t).card - min (clA p t).card 8) ((clL p t).card - (clG p t).card) i
end
end PWS
end
section
namespace PWL
open P512L hiding TT ckT cka gt lawC pb pt pts sT
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000
open ShrincsGolfCandidate.M167_2832.SplitLocal (fN f1 f2 f3 get fo mp tab ac)
def TT : List (List (List ℕ)) := [[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,4],[0,0,0,0,0,0,4,8],[0,0,0,0,0,4,8,12],[0,0,0,0,5,9,13,17],[0,0,0,6,11,15,19,23],[0,0,8,14,19,23,27,31]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,7],[0,0,0,0,0,0,5,16],[0,0,0,0,0,5,14,25],[0,0,0,0,5,14,23,34],[0,0,0,6,16,25,34,45],[0,0,7,19,29,38,47,58],[0,9,24,36,46,55,64,75]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,7],[0,0,0,0,0,0,6,20],[0,0,0,0,0,5,16,34],[0,0,0,0,5,15,30,48],[0,0,0,5,15,29,44,62],[0,0,5,16,31,45,60,78],[0,7,19,36,51,65,80,98],[0,16,36,53,68,82,97,115]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,7],[0,0,0,0,0,0,6,20],[0,0,0,0,0,5,17,38],[0,0,0,0,4,14,31,56],[0,0,0,4,13,28,49,74],[0,0,5,14,28,47,68,93],[0,5,15,30,49,68,89,114],[0,12,29,50,69,88,109,134],[0,21,46,67,86,105,126,151]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,6,13],[0,0,0,0,0,5,17,31],[0,0,0,0,4,14,32,53],[0,0,0,4,12,27,50,75],[0,0,4,12,25,45,72,97],[0,5,14,27,45,69,96,121],[0,10,24,43,66,90,117,142],[0,17,38,63,86,110,137,162],[0,26,55,80,103,127,154,179]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,5,11,18],[0,0,0,0,5,15,27,41],[0,0,0,5,14,29,47,68],[0,0,4,13,26,46,69,94],[0,5,13,26,44,69,96,121],[0,10,23,41,64,93,120,145],[0,15,33,57,85,114,141,166],[0,22,47,77,105,134,161,186],[0,31,64,94,122,151,178,203]],[[0,0,0,0,0,0,0,0],[0,0,0,0,5,10,16,23],[0,0,0,5,15,25,37,51],[0,0,5,15,29,44,62,83],[0,5,14,28,46,66,89,114],[0,10,23,41,64,89,116,141],[0,15,33,56,84,113,140,165],[0,20,43,72,105,134,161,186],[0,27,57,92,125,154,181,206],[0,36,74,109,142,171,198,223]],[[0,0,0,0,0,0,0,0],[0,0,0,6,11,16,22,29],[0,0,6,17,27,37,49,63],[0,6,17,33,47,62,80,101],[0,11,26,46,64,84,107,132],[0,16,35,59,82,107,134,159],[0,21,45,74,102,131,158,183],[0,26,55,90,123,152,179,204],[0,33,69,110,143,172,199,224],[0,42,86,127,160,189,216,241]],[[0,0,0,0,0,0,0,0],[0,0,7,13,18,23,29,36],[0,7,20,31,41,51,63,77],[0,13,31,47,61,76,94,115],[0,18,40,60,78,98,121,146],[0,23,49,73,96,121,148,173],[0,28,59,88,116,145,172,197],[0,33,69,104,137,166,193,218],[0,40,83,124,157,186,213,238],[0,49,100,141,174,203,230,255]]]
def cl (e : ℕ) : ℕ := Nat.sub e (Nat.sub e 11)
def sT (T : ℕ) : ℕ := cl (Nat.div (Nat.log2 (Nat.div (Nat.mul 2 (Nat.pow 255 4)) (Nat.pow T 4))) 2)
noncomputable def gt (m B T : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ _ => Nat.mul (Nat.pow T m) (Nat.pow B (sT T))) T
noncomputable def pb (a b c : ℕ) : ℕ :=
  Nat.add (Nat.add (cond (Nat.ble a 8) 0 (Nat.mul 4 (g3 TT 9 9 7))) (cond (Nat.ble b 8) 0 (Nat.mul 2 (g3 TT a 9 7))))
    (cond (Nat.ble c 6) 0 (g3 TT a b 7))
noncomputable def pt (G : List (List (List ℕ))) (Y a b c : ℕ) : List ℕ :=
  [fc a b c, dP G a b c, dN G a b c, Nat.add (Nat.mul (g3 TT a b c) Y) (pb a b c)]
noncomputable def pts (G : List (List (List ℕ))) (Y : ℕ) : List (List ℕ) :=
  tab 800 fun i => fN (Nat.div i 80) fun a => fN (Nat.mod (Nat.div i 8) 10) fun b => fN (Nat.mod i 8) fun c => pt G Y a b c
noncomputable def cka (m B C Y s a z : ℕ) (K : List ℕ) : Bool := fN (Nat.pow 255 (Nat.add m a)) fun d =>
  al (Nat.succ s) fun x => cond (Nat.beq (Nat.add a x) 0) true (fN (get 0 K x) fun k => fN (Nat.div z (Nat.pow Y x)) fun u => ckx B C d u k)
noncomputable def ckT (m B C Y q : ℕ) (K : List (List (List ℕ))) (AP AN F : List (List ℕ)) : Bool :=
  al (Nat.succ q) fun s => al 8 fun a => cond (Nat.ble a s)
    (fN (Nat.sub s a) fun b => fN (Nat.sub (zp AP F a b) (zp AN F a b)) fun z => cka m B C Y s a z (get [] (get [] K s) a)) true
noncomputable def lawC (m W WK q : ℕ) (K : List (List (List ℕ))) : Bool :=
  fN (Nat.pow 2 W) fun B => fN (Nat.pow 2 WK) fun C => fN (Nat.pow B 12) fun Y => f3 (mp (mp (mp (gt m B))) TT) fun G =>
  f2 (pts G Y) fun L => f3 (tab 8 fun S => fil S L) fun LL => f2 (own LL 1) fun AP => f2 (own LL 2) fun AN =>
  f2 (frn q Y) fun F => ckT m B C Y q K AP AN F
end PWL
end
section
namespace PWS
open P512S hiding Bd G_eq LawOK LawOK.mono LawOK.take ScOK TT_chk TT_eq TT_shape Tape Tc Tc_WL Tc_le WL WL_eq Wd base_ok card_wd count covZ cov_tau dig dig_le frZ frZ_le_one frZ_nonneg frZ_pow_le_one frZ_tw frZ_zero frac_card frc gG gt_eq instNonemptyWd instTape law8 lawC_spec law_ok load mom mom_split mom_succ okS own_leaf own_sum pb_eq pbn pre pre_nonneg round_law rounds_ok run_sound sT_le scQ scQ_ok scr step_ok sum_ind tau tau_cap tau_le tw two_moments wgt zN zN_eq zp_eq
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_lt pack_div pack_succ pack_append)
open ShrincsGolfCandidate.M167_2832.SplitFast (nth nth_eq nth_map)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_congr umean_mono umean_sum)
open P512
open PW
section
attribute [local instance 10] Classical.propDecidable
end
end PWS
end
