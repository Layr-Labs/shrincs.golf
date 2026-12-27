-- 2026-12-19, Kasimir. Use complete selector groups under the revised signing limit.
-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Updated 2026-12-18 by Kasimir. The 366-word HT0 extension has a
-- Added 2026-12-18 by Kasimir. Paired-middle digest, signer, verification
-- unchanged mathematical modules in Sikloon-btc PR 1008, 95b69c39d6fd,
-- modified 2026-12-16 by PiHiker from matejbester PR 974, 92c84d219cf3.
import ShrincsGolfCandidate.Match.UnsentFail
import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.WotsDpWord
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
import Mathlib.Data.List.GetD
import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.Match.CodeWBase
import ShrincsGolfCandidate.Match.SkelCodec
import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.Match.SkelCorrHt
import ShrincsGolfCandidate.Match.UnsentBudCost
import ShrincsGolfCandidate.S54F.Count
import ShrincsGolfCandidate.Match.NumParam
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.SkelCorrect
set_option debug.skipKernelTC true
-- 2026-12-18. Standalone numerical proof for 2753, based on the three-field
namespace ShrincsGolfCandidate.S2769.SelectorGate
structure Fields where
  x : Nat
  y : Nat
  z : Nat
structure Parts where
  base : Nat
  first : Nat
  second : Nat
  selectors : Nat
  carry : Nat
  spare : Nat
  index : Nat
def gate (f : Fields) := (f.x / 1342575) * 65536 + f.z / 281474976710656
def valid (f : Fields) := f.x < 2^38 ∧ f.y < 2^55 ∧ f.z < 2^64
def accept (f : Fields) := valid f ∧ f.x < 274877462925 ∧ gate f < 13288016000
def bounded (p : Parts) := p.base < 1342575 ∧ p.first < 281474976710656 ∧
  p.second < 281474976710656 ∧ p.selectors < 64 ∧ p.carry < 98000 ∧
  p.spare < 2 ∧ p.index < 135592
def parse (f : Fields) : Parts :=
  ⟨f.x % 1342575, f.y % 281474976710656, f.z % 281474976710656,
   f.y / 281474976710656 % 64, gate f % 98000,
   f.y / 281474976710656 / 64, gate f / 98000⟩
def pack (p : Parts) : Fields :=
  let v := p.carry + p.index * 98000
  ⟨p.base + v / 65536 * 1342575,
   p.first + (p.selectors + p.spare * 64) * 281474976710656,
   p.second + v % 65536 * 281474976710656⟩
theorem parse_bounded {f : Fields} (h : accept f) : bounded (parse f) := by
  simp only [parse, bounded, accept, valid, gate] at *
  omega
theorem pack_accept {p : Parts} (h : bounded p) : accept (pack p) := by
  simp only [pack, bounded, accept, valid, gate] at *
  omega
theorem parse_pack {p : Parts} (h : bounded p) : parse (pack p) = p := by
  cases p
  simp only [parse, pack, bounded, gate, Parts.mk.injEq] at *
  omega
theorem pack_parse {f : Fields} (h : accept f) : pack (parse f) = f := by
  cases f
  simp only [parse, pack, accept, valid, gate, Fields.mk.injEq] at *
  omega
theorem rejected {f : Fields} (h : ¬ accept f) : ¬ ∃ p, bounded p ∧ pack p = f := by
  rintro ⟨p,hp,rfl⟩
  exact h (pack_accept hp)
theorem multiplicity : 2 * 135592 = 271184 ∧
    2^38 / (39*135*255) = 204739 ∧
    204739 * 65536 / 98000 ≥ 135592 ∧
    2^99 * 1342575 * (2^48 * 2^48) * 64 * 271184 =
      2^18 * 4992 * 2160 * (2^70 * 255 * 2^102) * 271184 := by
  decide +kernel
def acc : ℚ := ((2^201 * 1342575 * 271184 : Nat) : ℚ) / 2^256
theorem acceptance : 0 < acc ∧ 98000 * acc ≤ 1 ∧ acc ≤ 1 / 2^16 ∧
    340 ≤ 46563389 * (13/16) * acc := by decide +kernel
theorem top_room : MERKLE_RADIX / (PK_R * 2 ^ mBit 3 1) ≤
    98000 * (612 * 2 ^ 80) := by decide +kernel
end ShrincsGolfCandidate.S2769.SelectorGate
-- 2026-12-18, Kasimir. 2,753-byte layout, independent of book weights.
-- Adapted from CodeWBase (PiHiker from matejbester #974, at 95b69c39d6fd).
namespace ShrincsGolfCandidate.CodeW.Paired
open ShrincsGolfCandidate.S2769.SelectorGate (Parts Fields parse pack accept bounded)
open Mean
abbrev Start := Fin 16 × Fin 512
abbrev Stop := Fin 4 × Fin 255
abbrev Atom := Fin 8 × Fin 256
abbrev Mid := Fin 2 × Atom × Atom
structure Selection where
  u : Fin 64
  first : Start
  second : Start
  mid : Fin 6 → Mid
  last : Stop
  deriving DecidableEq
def selectionEquiv : Selection ≃ Fin 64 × Start × Start × (Fin 6 → Mid) × Stop where
  toFun c := (c.u, c.first, c.second, c.mid, c.last)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype Selection := Fintype.ofEquiv _ selectionEquiv.symm
instance : Inhabited Selection := ⟨⟨0,default,default,default,default⟩⟩
theorem card_selection : Fintype.card Selection = 2^70 * 255 * 2^102 := by
  rw [Fintype.card_congr selectionEquiv]
  simp only [Start, Stop, Mid, Atom, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty]
  decide +kernel
def energy (b : Fin 2) (back : Bool) : Nat := if back then 9 - b.val else 8 + b.val
theorem steps : ∀ b : Fin 2, energy b false + energy b true = 17 ∧
    energy b false ∈ [8,9] ∧ energy b true ∈ [8,9] := by decide +kernel
abbrev Family (I X : Type) := X × (I → X)
def gather {I : Type} (t : Selection) (H : I → Selection)
    {X : Type} (f : Selection → X) : Family I X := (f t, fun i => f (H i))
def sortE (I : Type) : Family I Selection ≃
    Family I (Fin 64) × Family I Start × Family I Start ×
    (Fin 6 → Family I Mid) × Family I Stop where
  toFun p := (gather p.1 p.2 Selection.u, gather p.1 p.2 Selection.first,
    gather p.1 p.2 Selection.second, (fun j => gather p.1 p.2 (fun c => c.mid j)),
    gather p.1 p.2 Selection.last)
  invFun p := (⟨p.1.1, p.2.1.1, p.2.2.1.1, fun j => (p.2.2.2.1 j).1, p.2.2.2.2.1⟩,
    fun i => ⟨p.1.2 i, p.2.1.2 i, p.2.2.1.2 i, fun j => (p.2.2.2.1 j).2 i, p.2.2.2.2.2 i⟩)
  left_inv _ := rfl
  right_inv _ := rfl
def laneE (I : Type) : Family I Mid ≃ Family I (Fin 2) × Family I Atom × Family I Atom where
  toFun p := ((p.1.1, fun i => (p.2 i).1), (p.1.2.1, fun i => (p.2 i).2.1),
    (p.1.2.2, fun i => (p.2 i).2.2))
  invFun p := ((p.1.1, p.2.1.1, p.2.2.1), fun i => (p.1.2 i, p.2.1.2 i, p.2.2.2 i))
  left_inv _ := rfl
  right_inv _ := rfl
def extractMid (p : Parts) (leaves : Fin 6 → Fin 8 × Fin 8) (j : Fin 6) : Mid :=
  (Fin.ofNat 2 (p.selectors / 2^j.val),
    ((leaves j).1, Fin.ofNat 256 (p.first / 256^j.val)),
    ((leaves j).2, Fin.ofNat 256 (p.second / 256^j.val)))
theorem extract_roundtrip {p : Parts} (hp : bounded p) (leaves : Fin 6 → Fin 8 × Fin 8) :
    accept (pack p) ∧ extractMid (parse (pack p)) leaves = extractMid p leaves := by
  exact ⟨ShrincsGolfCandidate.S2769.SelectorGate.pack_accept hp,
    by rw [ShrincsGolfCandidate.S2769.SelectorGate.parse_pack hp]⟩
def rawLeaf (c : Selection) (r : Nat) : Nat :=
  if r = 0 then c.first.1.val else if r = 1 then c.second.1.val else
  if h : r < 14 then
    let x := c.mid ⟨(r-2)/2, by omega⟩
    if r % 2 = 0 then x.2.1.1.val else x.2.2.1.val
  else c.last.1.val
theorem leaf_bound (c : Selection) (r : Nat) : rawLeaf c r < 2 ^ roundL r := by
  unfold rawLeaf roundL
  split_ifs <;> first | exact Fin.isLt _ | omega
def path (c : Selection) : Choice where
  u := c.u
  lf r := ⟨rawLeaf c r.val, leaf_bound c r.val⟩
  wd _ := 0
def start (j : Fin 6) := 2 + 2 * j.val
theorem leaves_at (c : Selection) (j : Fin 6) :
    (path c).leaf (start j) = (c.mid j).2.1.1.val ∧
    (path c).leaf (start j + 1) = (c.mid j).2.2.1.val := by
  have v := j.isLt
  have a : start j ≥ 2 := by unfold start; omega
  have b : start j + 1 < 14 := by unfold start; omega
  have u : start j % 2 = 0 := by unfold start; omega
  have e : ∀ h : (start j - 2) / 2 < 6, (⟨(start j - 2) / 2,h⟩ : Fin 6) = j :=
    fun h => Fin.ext (by simp only [start]; omega)
  have f : ∀ h : (start j + 1 - 2) / 2 < 6, (⟨(start j + 1 - 2) / 2,h⟩ : Fin 6) = j :=
    fun h => Fin.ext (by simp only [start]; omega)
  simp only [Choice.leaf, dif_pos (show start j < 15 by omega),
    dif_pos (show start j + 1 < 15 by omega), path, rawLeaf,
    if_neg (show start j ≠ 0 by omega), if_neg (show start j ≠ 1 by omega),
    if_neg (show start j + 1 ≠ 0 by omega), if_neg (show start j + 1 ≠ 1 by omega),
    dif_pos (show start j < 14 by omega), dif_pos b, if_pos u,
    if_neg (show (start j + 1) % 2 ≠ 0 by omega), e, f, and_self]
end ShrincsGolfCandidate.CodeW.Paired
-- 2026-12-18, Kasimir. Paired transition for the 2,753-byte layout.
-- Adapted from CodeWBase (PiHiker from matejbester #974, at 95b69c39d6fd).
namespace ShrincsGolfCandidate.CodeW.Paired
open Mean
variable {I : Type}
abbrev Orders (I : Type) := Family I (Fin 2)
abbrev Data (I : Type) := Family I Atom
abbrev State (I : Type) := I → Fin 4
def advance (r : Nat) (k : State I) (a : Data I) : State I :=
  fun i => nt r (k i) a.1.1.val (a.2 i).1.val
theorem advance_mono (r : Nat) (k k' : State I) (a : Data I) (h : k ≤ k') :
    advance r k a ≤ advance r k' a := fun i => nt_mono r (h i) _ _
def both (r : Nat) (k : State I) (d : Family I Mid) : State I :=
  let v := laneE I d
  advance (r+1) (advance r k v.2.1) v.2.2
theorem both_mono (r : Nat) (k k' : State I) (d : Family I Mid) (h : k ≤ k') :
    both r k d ≤ both r k' d :=
  advance_mono _ _ _ _ (advance_mono _ _ _ _ h)
theorem next_pair {U : Nat} (hU : U = 16 ∨ U = 32 ∨ U = 64)
    (t : Selection) (H : I → Selection) (j : Fin 6) :
    (fun i => cls U (start j + 2) (path t) (path (H i))) =
      both (start j) (fun i => cls U (start j) (path t) (path (H i)))
        (gather t H (fun c => c.mid j)) := by
  funext i
  have a : start j + 1 < 14 := by unfold start; omega
  rw [cls_succ hU _ _ a, cls_succ hU _ _ (show start j < 14 by omega),
    (leaves_at t j).1, (leaves_at (H i) j).1,
    (leaves_at t j).2, (leaves_at (H i) j).2]
  rfl
abbrev Test (I : Type) := Bool → Orders I → State I → Data I → Prop
def paired (C : Test I) (r : Nat) (k : State I) (d : Family I Mid) : Prop :=
  let v := laneE I d
  C false v.1 k v.2.1 ∧ C true v.1 (advance r k v.2.1) v.2.2
theorem paired_mono {C : Test I}
    (hc : ∀ b o k k' a, k ≤ k' → C b o k' a → C b o k a)
    (r : Nat) (k k' : State I) (d : Family I Mid) (h : k ≤ k') :
    paired C r k' d → paired C r k d := by
  intro hd
  exact ⟨hc _ _ _ _ _ h hd.1, hc _ _ _ _ _ (advance_mono _ _ _ _ h) hd.2⟩
section
attribute [local instance 10] Classical.propDecidable
variable [Fintype I] [DecidableEq I]
theorem conditional_step (C : Test I) (r : Nat) (F : State I → ℚ) (k : State I) :
    Stp (paired C r) (both r) F k =
      umean (Orders I) (fun o => Stp (C false o) (advance r)
        (Stp (C true o) (advance (r+1)) F) k) := by
  unfold Stp
  rw [← umean_equiv (laneE I).symm, umean_prod]
  apply umean_congr
  intro o
  rw [umean_prod]
  apply umean_congr
  intro x
  by_cases h : C false o k x
  · rw [if_pos h]
    apply umean_congr
    intro y
    simp only [paired, both, Equiv.apply_symm_apply, h, true_and]
  · rw [if_neg h]
    have hz : ∀ y : Data I,
        (if paired C r k ((laneE I).symm (o,x,y))
          then F (both r k ((laneE I).symm (o,x,y))) else 0) = 0 := by
      intro y
      simp only [paired, Equiv.apply_symm_apply, h, false_and, if_false]
    rw [umean_congr hz, umean_const]
theorem good_step {C : Test I}
    (hc : ∀ b o k k' a, k ≤ k' → C b o k' a → C b o k a)
    (r : Nat) {F : State I → ℚ} (hF : Good F) :
    Good (Stp (paired C r) (both r) F) :=
  hF.stp (paired_mono hc r) (both_mono r)
end
end ShrincsGolfCandidate.CodeW.Paired
-- 2026-12-18, Kasimir. 2,753-byte shared-order middle products.
namespace ShrincsGolfCandidate.CodeW.Paired
open Mean
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable def run (F : State I → ℚ) : (n : Nat) → (Fin n → Test I) →
    (Fin n → Nat) → (Fin n → Family I Mid) → State I → ℚ
  | 0, _, _, _, k => F k
  | n+1, C, R, d, k =>
    if paired (C 0) (R 0) k (d 0) then
      run F n (fun i => C i.succ) (fun i => R i.succ) (fun i => d i.succ)
        (both (R 0) k (d 0))
    else 0
noncomputable def value (F : State I → ℚ) : (n : Nat) → (Fin n → Test I) →
    (Fin n → Nat) → State I → ℚ
  | 0, _, _ => F
  | n+1, C, R => fun k => umean (Orders I) (fun o =>
      Stp (C 0 false o) (advance (R 0))
        (Stp (C 0 true o) (advance (R 0+1))
          (value F n (fun i => C i.succ) (fun i => R i.succ))) k)
theorem value_step (F : State I → ℚ) (n : Nat) (C : Fin (n+1) → Test I)
    (R : Fin (n+1) → Nat) :
    value F (n+1) C R = Stp (paired (C 0) (R 0)) (both (R 0))
      (value F n (fun i => C i.succ) (fun i => R i.succ)) := by
  funext k
  rw [conditional_step]
  rfl
theorem mean_run (F : State I → ℚ) : ∀ n (C : Fin n → Test I)
    (R : Fin n → Nat) (k : State I),
    umean (Fin n → Family I Mid) (fun d => run F n C R d k) = value F n C R k
  | 0, _, _, k => by simpa only [run, value] using
      (umean_const (Fin 0 → Family I Mid) (F k))
  | n+1, C, R, k => by
    rw [value_step, ← umean_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Family I Mid)),
      umean_prod]
    unfold Stp
    apply umean_congr
    intro x
    simp only [run, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    by_cases h : paired (C 0) (R 0) k x
    · simp only [if_pos h]
      exact mean_run F n _ _ _
    · simp only [if_neg h]
      exact umean_const _ _
theorem value_good {F : State I → ℚ} (h : Good F) :
    ∀ n (C : Fin n → Test I) (R : Fin n → Nat),
      (∀ j b o k k' a, k ≤ k' → C j b o k' a → C j b o k a) →
      Good (value F n C R)
  | 0, _, _, _ => h
  | n+1, C, R, hc => by
    rw [value_step]
    exact good_step (hc 0) _ (value_good h n _ _ fun j => hc j.succ)
abbrev Ends (I : Type) := Family I (Fin 64) × Family I Start × Family I Start × Family I Stop
def orderE (I : Type) : Family I Selection ≃ Ends I × (Fin 6 → Family I Mid) :=
  (Paired.sortE I).trans
    { toFun := fun p => ((p.1,p.2.1,p.2.2.1,p.2.2.2.2),p.2.2.2.1)
      invFun := fun p => (p.1.1,p.1.2.1,p.1.2.2.1,p.2,p.1.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
theorem six_pairs (F : Ends I → State I → ℚ)
    (C : Ends I → Fin 6 → Test I) (K : Ends I → State I) :
    umean (Family I Selection) (fun d =>
      let p := orderE I d
      run (F p.1) 6 (C p.1) start p.2 (K p.1)) =
    umean (Ends I) (fun e => value (F e) 6 (C e) start (K e)) := by
  rw [← umean_equiv (orderE I).symm, umean_prod]
  apply umean_congr
  intro e
  simp only [Equiv.apply_symm_apply]
  exact mean_run _ _ _ _ _
end ShrincsGolfCandidate.CodeW.Paired
-- 2026-12-18, Kasimir. 2,753-byte middle choices and their gate.
namespace ShrincsGolfCandidate.CodeW.Paired
open ShrincsGolfCandidate.S2769.SelectorGate
def chunks {b n : Nat} [NeZero b] (x : Fin (b^n)) (j : Fin n) : Fin b :=
  Fin.ofNat b (x.val / b^j.val)
theorem chunks_injective (b n : Nat) [NeZero b] :
    Function.Injective (chunks (b:=b) (n:=n)) := by
  intro x y he
  have up : ∀ i ≤ n, x.val / b^i = y.val / b^i → x.val = y.val := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi h
      apply ih (by omega)
      have hd : x.val / b^i % b = y.val / b^i % b :=
        congrArg Fin.val (congrFun he ⟨i,hi⟩)
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
      conv_lhs => rw [← Nat.mod_add_div (x.val / b^i) b]
      rw [h,hd,Nat.mod_add_div]
  exact Fin.ext (up n le_rfl ((Nat.div_eq_of_lt x.isLt).trans (Nat.div_eq_of_lt y.isLt).symm))
theorem chunks_bijective (b n : Nat) [NeZero b] :
    Function.Bijective (chunks (b:=b) (n:=n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨chunks_injective _ _, ?_⟩
  simp [Fintype.card_pi]
abbrev Leaves := Fin 6 → Fin 8 × Fin 8
abbrev Chunks := Fin (2^6) × Fin (256^6) × Fin (256^6)
abbrev Channels := (Fin 6 → Fin 2) × (Fin 6 → Fin 256) × (Fin 6 → Fin 256)
def channelsE : Leaves × Channels ≃ (Fin 6 → Mid) where
  toFun p j := (p.2.1 j, ((p.1 j).1, p.2.2.1 j), ((p.1 j).2, p.2.2.2 j))
  invFun c := ((fun j => ((c j).2.1.1, (c j).2.2.1)),
    (fun j => (c j).1), (fun j => (c j).2.1.2), fun j => (c j).2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
noncomputable def seqE (b : Nat) [NeZero b] := Equiv.ofBijective _ (chunks_bijective b 6)
noncomputable def interleave : Leaves × Chunks ≃ (Fin 6 → Mid) :=
  (Equiv.prodCongr (Equiv.refl Leaves) (Equiv.prodCongr (seqE 2)
    (Equiv.prodCongr (seqE 256) (seqE 256)))).trans channelsE
theorem interleave_apply (l : Leaves) (x : Chunks) (j : Fin 6) :
    interleave (l,x) j =
    (Fin.ofNat 2 (x.1.val / 2^j.val),
      ((l j).1, Fin.ofNat 256 (x.2.1.val / 256^j.val)),
      ((l j).2, Fin.ofNat 256 (x.2.2.val / 256^j.val))) := rfl
abbrev Other := Fin 1342575 × Fin 98000 × Fin 2 × Fin 135592
def combine (x : Chunks) (f : Other) : Parts :=
  ⟨f.1.val,x.2.1.val,x.2.2.val,x.1.val,f.2.1.val,f.2.2.1.val,f.2.2.2.val⟩
theorem combine_bounded (x : Chunks) (f : Other) : bounded (combine x f) :=
  ⟨f.1.isLt, x.2.1.isLt, x.2.2.isLt, x.1.isLt, f.2.1.isLt, f.2.2.1.isLt, f.2.2.2.isLt⟩
def takeChunks (p : Parts) (h : bounded p) : Chunks :=
  (⟨p.selectors,h.2.2.2.1⟩, ⟨p.first,h.2.1⟩, ⟨p.second,h.2.2.1⟩)
def takeOther (p : Parts) (h : bounded p) : Other :=
  (⟨p.base,h.1⟩, ⟨p.carry,h.2.2.2.2.1⟩, ⟨p.spare,h.2.2.2.2.2.1⟩, ⟨p.index,h.2.2.2.2.2.2⟩)
private theorem split_combine (x : Chunks × Other) (p : Parts) (h : bounded p)
    (e : p = combine x.1 x.2) : (takeChunks p h, takeOther p h) = x := by
  subst p
  rfl
def gateE : { f : Fields // accept f } ≃ Chunks × Other where
  toFun f := (takeChunks (parse f.val) (parse_bounded f.property),
    takeOther (parse f.val) (parse_bounded f.property))
  invFun x := ⟨pack (combine x.1 x.2), pack_accept (combine_bounded x.1 x.2)⟩
  left_inv f := Subtype.ext (pack_parse f.property)
  right_inv x := split_combine x _ (parse_bounded (pack_accept (combine_bounded x.1 x.2)))
    (parse_pack (combine_bounded x.1 x.2))
noncomputable def middleE :
    Leaves × { f : Fields // accept f } ≃ (Fin 6 → Mid) × Other :=
  ((Equiv.prodCongr (Equiv.refl Leaves) gateE).trans
    (Equiv.prodAssoc Leaves Chunks Other).symm).trans
    (Equiv.prodCongr interleave (Equiv.refl Other))
theorem middleE_apply (l : Leaves) (f : Fields) (h : accept f) :
    (middleE (l, ⟨f,h⟩)).1 = extractMid (parse f) l := rfl
theorem middleE_onto (w : Fin 6 → Mid) (o : Other) :
    ∃! x, middleE x = (w,o) :=
  ⟨middleE.symm (w,o), middleE.apply_symm_apply _, fun y hy =>
    middleE.injective (hy.trans (middleE.apply_symm_apply _).symm)⟩
end ShrincsGolfCandidate.CodeW.Paired
-- 2026-12-18, Kasimir. 2,753-byte accepted digest factorization.
namespace ShrincsGolfCandidate.CodeW.Paired
open ShrincsGolfCandidate.S2769.SelectorGate
def takeLow (a b : Nat) [NeZero a] : Fin (a*b) ≃ Fin a × Fin b where
  toFun x := (⟨x.val % a, Nat.mod_lt _ (NeZero.pos _)⟩,
    ⟨x.val / a, (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr (x.isLt.trans_eq (Nat.mul_comm a b))⟩)
  invFun x := ⟨x.1.val + a*x.2.val, by
    calc
      _ < a * (x.2.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]; exact Nat.add_lt_add_left x.1.isLt _
      _ ≤ a * b := Nat.mul_le_mul_left _ x.2.isLt⟩
  left_inv x := Fin.ext (Nat.mod_add_div x.val a)
  right_inv x := by
    have h := NeZero.pos a
    apply Prod.ext <;> apply Fin.ext
    · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt x.1.isLt)
    · change (x.1.val + a * x.2.val) / a = x.2.val
      rw [Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt x.1.isLt, Nat.zero_add]
def peel (a : Nat) [NeZero a] {b : Nat} {B : Type} (e : Fin b ≃ B) :=
  (takeLow a b).trans (Equiv.prodCongr (Equiv.refl _) e)
def pairLeaf : (Fin 6 → Fin 64) ≃ Leaves where
  toFun c j := takeLow 8 8 (c j)
  invFun c j := (takeLow 8 8).symm (c j)
  left_inv c := funext fun _ => (takeLow 8 8).symm_apply_apply _
  right_inv c := funext fun _ => (takeLow 8 8).apply_symm_apply _
abbrev Raw := Fin 512 × Fin 512 × Fin 128 × Fin 16 × Fin 64 ×
  Fin 16 × Fin 16 × Leaves × Fin 4 × Fin 512 × Fin 512
noncomputable def rawE : Fin (2^99) ≃ Raw :=
  let tail := peel 4 (takeLow 512 512)
  let leaf := (takeLow (64^6) (4*(512*512))).trans
    (Equiv.prodCongr ((seqE 64).trans pairLeaf) tail)
  peel 512 (peel 512 (peel 128 (peel 16 (peel 64 (peel 16 (peel 16 leaf))))))
abbrev Remain := Fin 98000 × Fin 2 × Fin 135592
abbrev Extra := (Fin 39 × Fin 135 × Fin 255) × Remain
def extraE : Other ≃ Extra := Equiv.prodCongr (peel 39 (takeLow 135 255)) (Equiv.refl _)
abbrev PosBits := Fin 512 × (Fin 128 × Fin 39) × Fin 512 × (Fin 16 × Fin 135)
abbrev Slots := Fin 512 × Fin 4992 × Fin 512 × Fin 2160
abbrev Pieces := Fin 64 × Start × Start × (Leaves × Chunks) × Stop
def slotE : PosBits ≃ Slots :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (takeLow 128 39).symm
    (Equiv.prodCongr (Equiv.refl _) (takeLow 16 135).symm))
noncomputable def choicesE : Pieces ≃ Selection :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr interleave (Equiv.refl _))))).trans
    selectionEquiv.symm
def arrange : Raw × Chunks × Extra ≃ PosBits × Pieces × Remain where
  toFun p :=
    let r := p.1
    let s := r.2.2.2.2
    let t := s.2.2.2
    let b := p.2.2.1
    ((r.1,(r.2.2.1,b.1),r.2.1,(r.2.2.2.1,b.2.1)),
     (s.1,(s.2.1,t.2.2.1),(s.2.2.1,t.2.2.2),(t.1,p.2.1),(t.2.1,b.2.2)),p.2.2.2)
  invFun q :=
    let l := q.1
    let c := q.2.1
    let x := c.2.2.2
    ((l.1,l.2.2.1,l.2.1.1,l.2.2.2.1,c.1,c.2.1.1,c.2.2.1.1,x.1.1,x.2.1,
      c.2.1.2,c.2.2.1.2),x.1.2,(l.2.1.2,l.2.2.2.2,x.2.2),q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
abbrev Accepted := Fin (2^99) × {f : Fields // accept f}
noncomputable def digestE : Accepted ≃ Slots × Selection × Remain :=
  ((Equiv.prodCongr rawE (gateE.trans (Equiv.prodCongr (Equiv.refl _) extraE))).trans
    arrange).trans (Equiv.prodCongr slotE (Equiv.prodCongr choicesE (Equiv.refl _)))
theorem digest_onto (p : Slots) (c : Selection) (r : Remain) :
    ∃! a, digestE a = (p,c,r) :=
  ⟨digestE.symm (p,c,r), digestE.apply_symm_apply _, fun a h =>
    digestE.injective (h.trans (digestE.apply_symm_apply _).symm)⟩
theorem multiplicity : Fintype.card (Fin 2 × Fin 135592) = 271184 ∧
    Fintype.card Slots = 2^18 * 4992 * 2160 ∧
    Fintype.card Remain = 98000 * 271184 := by
  simp only [Slots, Remain, Fintype.card_prod, Fintype.card_fin]
  decide +kernel
end ShrincsGolfCandidate.CodeW.Paired
-- 2026-12-18, Kasimir. 2,753-byte accepted digest from a 256-bit answer.
namespace ShrincsGolfCandidate.CodeW.Paired
open ShrincsGolfCandidate.S2769.SelectorGate
def bitE : BitVec 256 ≃ Fin (2^256) where
  toFun x := ⟨x.toNat,x.isLt⟩
  invFun x := BitVec.ofNat 256 x.val
  left_inv x := BitVec.eq_of_toNat_eq (by
    change (BitVec.ofNat 256 x.toNat).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
  right_inv x := Fin.ext (by
    change (BitVec.ofNat 256 x.val).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])
abbrev Low := Fin (2^64) × Fin (2^26) × Fin (2^9)
abbrev High := Fin (2^38) × Fin (2^55) × Fin (2^64)
abbrev Six := Fin (2^64) × Fin (2^26) × Fin (2^38) × Fin (2^9) × Fin (2^55) × Fin (2^64)
def lowE : Fin (2^99) ≃ Low := peel (2^64) (takeLow (2^26) (2^9))
def highE : High ≃ {f : Fields // valid f} where
  toFun x := ⟨⟨x.1.val,x.2.1.val,x.2.2.val⟩,x.1.isLt,x.2.1.isLt,x.2.2.isLt⟩
  invFun x := (⟨x.val.x,x.property.1⟩, ⟨x.val.y,x.property.2.1⟩, ⟨x.val.z,x.property.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
def reorder : Six ≃ Low × High where
  toFun x := ((x.1,x.2.1,x.2.2.2.1),x.2.2.1,x.2.2.2.2)
  invFun x := (x.1.1,x.1.2.1,x.2.1,x.1.2.2,x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
def answerE : BitVec 256 ≃ Fin (2^99) × {f : Fields // valid f} :=
  let six : Fin (2^256) ≃ Six := peel (2^64) (peel (2^26) (peel (2^38)
    (peel (2^9) (takeLow (2^55) (2^64)))))
  bitE.trans (six.trans (reorder.trans (Equiv.prodCongr lowE.symm highE)))
def allowed (a : BitVec 256) : Prop := accept (answerE a).2.val
def insertValid (x : Accepted) : Fin (2^99) × {f : Fields // valid f} :=
  (x.1, ⟨x.2.val,x.2.property.1⟩)
theorem restore (x : Accepted) :
    allowed (answerE.symm (insertValid x)) := by
  unfold allowed
  rw [Equiv.apply_symm_apply]
  exact x.2.property
def admitE : {a : BitVec 256 // allowed a} ≃ Accepted where
  toFun x := ((answerE x.val).1,⟨(answerE x.val).2.val, x.property⟩)
  invFun x := ⟨answerE.symm (insertValid x), restore x⟩
  left_inv x := Subtype.ext (answerE.symm_apply_apply x.val)
  right_inv x := by
    have e := answerE.apply_symm_apply (insertValid x)
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun z : Fin (2^99) × {f : Fields // valid f} => z.2.val) e
    exact Prod.ext e1 (Subtype.ext e2)
abbrev Result := Slots × Selection × Remain
noncomputable def decoded : {a : BitVec 256 // allowed a} ≃ Result := admitE.trans digestE
theorem rejected_input (a : BitVec 256) (h : ¬ allowed a) :
    ¬ ∃ x, (decoded.symm x).val = a := by
  rintro ⟨x,rfl⟩
  exact h (decoded.symm x).property
abbrev Free := Fin 2 × Fin 135592
abbrev Pick := Slots × Selection × Free
def insertCarry (target : Slots → Fin 98000) (x : Pick) : Result :=
  (x.1,x.2.1,target x.1,x.2.2)
def correct (target : Slots → Fin 98000) (a : BitVec 256) : Prop :=
  ∃ h : allowed a, (decoded ⟨a,h⟩).2.2.1 = target (decoded ⟨a,h⟩).1
theorem correct_insert (target : Slots → Fin 98000) (x : Pick) :
    correct target (decoded.symm (insertCarry target x)).val := by
  refine ⟨(decoded.symm (insertCarry target x)).property,?_⟩
  change (decoded (decoded.symm (insertCarry target x))).2.2.1 =
    target (decoded (decoded.symm (insertCarry target x))).1
  rw [Equiv.apply_symm_apply]
  rfl
noncomputable def targetE (target : Slots → Fin 98000) :
    {a : BitVec 256 // correct target a} ≃ Pick where
  toFun x :=
    let y := decoded ⟨x.val,x.property.choose⟩
    (y.1,y.2.1,y.2.2.2)
  invFun x := ⟨(decoded.symm (insertCarry target x)).val,correct_insert target x⟩
  left_inv x := by
    let a : {a : BitVec 256 // allowed a} := ⟨x.val,x.property.choose⟩
    have h : (decoded a).2.2.1 = target (decoded a).1 := x.property.choose_spec
    have e : insertCarry target ((decoded a).1,(decoded a).2.1,(decoded a).2.2.2) = decoded a := by
      unfold insertCarry
      simp only [← h]
    have h1 := (congrArg decoded.symm e).trans (decoded.symm_apply_apply a)
    have h2 := congrArg Subtype.val h1
    exact Subtype.ext h2
  right_inv x := congrArg (fun y : Result => (y.1,y.2.1,y.2.2.2))
    (decoded.apply_symm_apply (insertCarry target x))
open scoped Classical
theorem count_target (target : Slots → Fin 98000) :
    Fintype.card {a : BitVec 256 // correct target a} =
      2^18 * 4992 * 2160 * (2^70 * 255 * 2^102) * 271184 := by
  rw [Fintype.card_congr (targetE target)]
  simp only [Pick, Fintype.card_prod, card_selection, multiplicity.2.1, Free, Fintype.card_fin]
  decide +kernel
end ShrincsGolfCandidate.CodeW.Paired
-- 2026-12-18, Kasimir. 2,753-byte accepted digest multiplicity.
namespace ShrincsGolfCandidate.CodeW.Paired
open ShrincsGolfCandidate.S2769 (HTPos lw htN htDeep pickLeaf pickLeaf_lt)
open Finset
open scoped Classical
def position (s : Slots) : HTPos :=
  ⟨s.1, ⟨pickLeaf 1 s.2.1.val,pickLeaf_lt (l:=1) s.2.1.isLt (by decide)⟩,
    s.2.2.1, ⟨pickLeaf 3 s.2.2.2.val,pickLeaf_lt (l:=3) s.2.2.2.isLt (by decide)⟩⟩
noncomputable def dec (a : BitVec 256) : Option (HTPos × Selection × Fin 98000) :=
  if h : allowed a then
    let x := decoded ⟨a,h⟩
    some (position x.1,x.2.1,x.2.2.1)
  else none
@[irreducible] def keeping (n l lf : Nat) : Finset (Fin n) :=
  univ.filter (fun v => pickLeaf l v.val = lf)
private theorem keeping_eq (n l lf : Nat) :
    (keeping n l lf).card = ((range n).filter fun v => pickLeaf l v = lf).card := by
  unfold keeping
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt,(mem_filter.mp hi).2⟩
  · intro i _ j _ e
    exact Fin.ext e
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact ⟨⟨i,mem_range.mp a⟩,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
private theorem card_kept (l : Nat) (k : Fin (htN l)) :
    (keeping (5 * htDeep l + 6 * (htN l - htDeep l)) l k.val).card = lw l k.val := by
  rw [keeping_eq]
  exact Dig.card_pick (D:=htDeep l) k.isLt
@[irreducible] def fiber (n m x y : Nat) (A : Type) [Fintype A] : Finset (Fin n × Fin m × A) :=
  keeping n 1 x ×ˢ keeping m 3 y ×ˢ univ
theorem fiber_card (n m x y : Nat) (A : Type) [Fintype A] :
    (fiber n m x y A).card =
      (keeping n 1 x).card * (keeping m 3 y).card * Fintype.card A := by
  rw [fiber,card_product,card_product,card_univ,Nat.mul_assoc]
theorem fiber_mem (n m x y : Nat) (A : Type) [Fintype A] (i : Fin n × Fin m × A) :
    i ∈ fiber n m x y A ↔ pickLeaf 1 i.1.val = x ∧ pickLeaf 3 i.2.1.val = y := by
  simp only [fiber, mem_product, keeping, mem_filter, mem_univ, true_and, and_true]
abbrev Ix := Fin 4992 × Fin 2160 × Free
@[irreducible] def indices (p : HTPos) : Finset Ix := fiber 4992 2160 p.lf1.val p.lf3.val Free
theorem indices_card (p : HTPos) : (indices p).card = p.slot * 271184 := by
  have a : (keeping 4992 1 p.lf1.val).card = lw 1 p.lf1.val := card_kept 1 p.lf1
  have b : (keeping 2160 3 p.lf3.val).card = lw 3 p.lf3.val := card_kept 3 p.lf3
  unfold indices
  exact (fiber_card 4992 2160 p.lf1.val p.lf3.val Free).trans
    (congrArg₂ Nat.mul (congrArg₂ Nat.mul a b) multiplicity.1)
theorem indices_iff (p : HTPos) (i : Ix) :
    i ∈ indices p ↔ pickLeaf 1 i.1.val = p.lf1.val ∧ pickLeaf 3 i.2.1.val = p.lf3.val := by
  unfold indices
  exact fiber_mem 4992 2160 p.lf1.val p.lf3.val Free i
def put (p : HTPos) (c : Selection) (t : Fin 98000) (i : Ix) : Result :=
  ((p.lf0,i.1,p.lf2,i.2.1),c,t,i.2.2)
def get (x : Result) : Ix := (x.1.2.1,x.1.2.2.2,x.2.2.2)
def out (x : Result) := (position x.1,x.2.1,x.2.2.1)
theorem restore_result (x : Result) : put (out x).1 (out x).2.1 (out x).2.2 (get x) = x := rfl
theorem mem_indices (x : Result) : get x ∈ indices (out x).1 :=
  (indices_iff _ _).mpr ⟨rfl,rfl⟩
theorem result_put (p : HTPos) (c : Selection) (t : Fin 98000) (i : Ix)
    (hi : i ∈ indices p) : out (put p c t i) = (p,c,t) := by
  obtain ⟨a,b⟩ := (indices_iff _ _).mp hi
  cases p
  simp only [out, put, position, Prod.mk.injEq, HTPos.mk.injEq, Fin.ext_iff] at *
  exact ⟨⟨trivial,a,trivial,b⟩,trivial⟩
theorem decode_result (x : Result) : dec (decoded.symm x).val = some (out x) := by
  rw [dec, dif_pos (decoded.symm x).property]
  change some (out (decoded (decoded.symm x))) = _
  rw [Equiv.apply_symm_apply]
theorem count_exact (p : HTPos) (c : Selection) (t : Fin 98000) :
    (univ.filter fun a => dec a = some (p,c,t)).card = p.slot * 271184 := by
  rw [← indices_card]
  symm
  refine card_bij (fun i _ => (decoded.symm (put p c t i)).val) ?_ ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [decode_result, result_put p c t i hi]
  · intro i _ j _ e
    have e' : decoded.symm (put p c t i) = decoded.symm (put p c t j) := Subtype.ext e
    have e'' := congrArg get (decoded.symm.injective e')
    exact e''
  · intro a ha
    have e := (mem_filter.mp ha).2
    by_cases h : allowed a
    · let r := decoded ⟨a,h⟩
      have er : out r = (p,c,t) := by
        rw [dec, dif_pos h] at e
        exact Option.some.inj e
      have hm := mem_indices r
      have he := restore_result r
      rw [er] at hm he
      refine ⟨get r,hm,?_⟩
      change put p c t (get r) = r at he
      rw [he]
      exact congrArg (fun w : {z : BitVec 256 // allowed z} => w.val)
        (decoded.symm_apply_apply ⟨a,h⟩)
    · rw [dec, dif_neg h] at e
      cases e
end ShrincsGolfCandidate.CodeW.Paired
-- 2026-12-18, Kasimir. 2,753-byte verifier, modified dispatch and costs.
-- Adapted from SkelScheme and BudCount at 95b69c39d6fd
-- (PiHiker from matejbester #974). The books remain explicit parameters.
namespace ShrincsGolfCandidate.S2769.PairedVerify
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery order ftsEdgeOff compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.CodeW (capAt capsAt wordsAt wordsAt_ok BookOK)
open ShrincsGolfCandidate.CodeW.Paired (Selection energy path)
open scoped BigOperators
structure Books where
  table : Nat → List (List Nat)
  eight : BookOK [8,8,6] 8 256 (table 8)
  nine : BookOK [8,8,6] 9 256 (table 9)
structure Item where
  pos : HTPos
  c : Selection
def Item.ch (g : Item) := path g.c
def Item.owner (g : Item) := CodeW.owner g.pos.U g.ch
def pickMid (c : Selection) (r : Nat) := c.mid (Fin.ofNat 6 ((r-2)/2))
def weight (c : Selection) (r : Nat) :=
  if 2 ≤ r ∧ r < 14 then energy (pickMid c r).1 (decide (r%2=1)) else roundE r
def midRank (c : Selection) (r : Nat) : Fin 256 :=
  if r%2=1 then (pickMid c r).2.2.2 else (pickMid c r).2.1.2
def edgeRank (c : Selection) (r : Nat) : Nat :=
  if r = 0 then c.first.2.val else if r = 1 then c.second.2.val else c.last.2.val
def digits (B : Books) (g : Item) (r : Nat) :=
  if 2 ≤ r ∧ r < 14 then (B.table (weight g.c r)).getD (midRank g.c r).val []
  else (wordsAt g.pos.U (g.owner r) r).getD (edgeRank g.c r) []
private theorem get_book {cs : List Nat} {e n : Nat} {w : List (List Nat)}
    (hw : BookOK cs e n w) (i : Nat) (hi : i < n) :
    let ds := w.getD i []
    ds.length = cs.length ∧ ds.sum = e ∧ ∀ d < ds.length, ds.getD d 0 ≤ cs.getD d 0 := by
  apply hw.2
  have he := hi.trans_eq hw.1.symm
  rw [List.getD_eq_getElem _ _ he]
  exact List.getElem_mem he
theorem digits_spec (B : Books) (g : Item) {r : Nat} (hr : r < 15) :
    let ds := digits B g r
    ds.length = (capsAt g.pos.U (g.owner r) r).length ∧ ds.sum = weight g.c r ∧
    ∀ d < ds.length, ds.getD d 0 ≤ (capsAt g.pos.U (g.owner r) r).getD d 0 := by
  by_cases h : 2 ≤ r ∧ r < 14
  · have hc : capsAt g.pos.U (g.owner r) r = [8,8,6] := by
      simp only [capsAt, CodeW.caps, if_neg (show r ≠ 1 by omega),
        if_neg (show r ≠ 0 by omega), if_neg (show ¬r < 2 by omega), if_pos h.2]
    have he : weight g.c r = 8 ∨ weight g.c r = 9 := by
      simp only [weight, if_pos h, energy]
      split <;> omega
    simp only [digits, if_pos h, hc]
    rcases he with he | he
    · rw [he]; exact get_book B.eight _ (midRank g.c r).isLt
    · rw [he]; exact get_book B.nine _ (midRank g.c r).isLt
  · simp only [digits, weight, if_neg h]
    apply get_book (wordsAt_ok _ _ _ hr)
    unfold edgeRank roundN
    split_ifs <;> omega
def charge (c : Selection) (U ow r : Nat) : Nat :=
  (∑ d ∈ Finset.range (roundL r), capAt U ow r d) + weight c r + (roundL r - 1) +
    if r = 14 then 0 else 1
private theorem capsAt_length (U ow r : Nat) (hr : r < 15) :
    (capsAt U ow r).length = roundL r + if r = 14 then 1 else 0 := by
  unfold capsAt
  by_cases h : r = 1
  · subst r
    simp only [if_true, show 1 ≠ 14 by decide, if_false]
    split_ifs <;> rfl
  · rw [if_neg h]
    interval_cases r <;> rfl
private theorem extraAt_off (U r ow lf : Nat) (hr : r = 0 ∨ r = 14) :
    smExtraAt U r ow lf = false := by
  rcases hr with rfl | rfl <;> simp [smExtraAt, smMaskedAt, smMasks]
private theorem filter_step (f : Nat → Bool) (n : Nat) :
    ((List.range (n + 1)).filter f).length =
      ((List.range n).filter f).length + if f n then 1 else 0 := by
  rw [List.range_succ, ← List.countP_eq_length_filter, List.countP_append,
    List.countP_singleton, List.countP_eq_length_filter]
def rounds (B : Books) (gd : Item) (p : ParsedSig) : Nat → Node × Node → OracleComp HashSpec (Node × Node)
  | 0, t => pure t
  | r + 1, t => do
      let ds := digits B gd r
      let lf := gd.ch.leaf r
      let nd ← if r = 14 then ftsChainM gd.pos.nat 14 (gd.owner 14) 2 lf (cap 14 2 - ds.getD 2 0) (ds.getD 2 0) p.guard
        else ftsVerifyMergeM gd.pos.U gd.pos.nat r (gd.owner r) lf t
      let t' ← ftsVerifyClimbM gd.pos.U gd.pos.nat r (gd.owner r) (p.non 4) ds (fun d => p.chainLike (1 + ftsEdgeOff r + d)) (roundL r) lf nd
      rounds B gd p r t'
def verifyM (B : Books) (gd : Item) (p : ParsedSig) : OracleComp HashSpec (Node × Node) := do
  let t ← rounds B gd p ROUNDS 0
  let ans ← hQuery (wireRootN gd.pos.nat (gd.owner 0) 0 t.1 t.2)
  let h := gd.pos.uLog - 1
  let nd ← climbM (wireBgsMerkle gd.pos.nat) (sibAt gd.pos p) h 0 (gd.owner 0) (merkleNodeOf ans)
  pure (order (gd.owner 0 / 2 ^ h) nd (sibAt gd.pos p h nd))
theorem cost_rounds (h : Hash) (B : Books) (gd : Item) (p : ParsedSig) : ∀ n t, n ≤ 15 →
    compBlocks h (rounds B gd p n t) = (∑ r ∈ Finset.range n, charge gd.c gd.pos.U (gd.owner r) r) +
      ((List.range n).filter fun r => smExtraAt gd.pos.U r (gd.owner r) (gd.ch.leaf r)).length
  | 0, _, _ => rfl
  | r + 1, t, hn => by
    have hr : r < 15 := by omega
    have hw := digits_spec B gd hr
    have hs := sum_getD _ _ (hw.1.trans (capsAt_length gd.pos.U (gd.owner r) r hr))
    rw [hw.2.1] at hs
    rw [rounds, Finset.sum_range_succ, filter_step, charge]
    by_cases c : r = 14
    · subst c
      rw [if_pos rfl, Finset.sum_range_succ] at hs
      simp only [if_true, compBlocks_bind, cost_ftsChain, cost_ftsClimb,
        extraAt_off gd.pos.U 14 _ _ (Or.inr rfl), Bool.false_eq_true, if_false]
      rw [cost_rounds h B gd p 14 _ (by omega), Finset.sum_add_distrib]
      change _ + (digits B gd 14).getD 2 0 = _ at hs
      omega
    · rw [if_neg c, Nat.add_zero] at hs
      simp only [if_neg c, compBlocks_bind, cost_ftsVerifyMerge, cost_ftsClimb]
      rw [cost_rounds h B gd p r _ (by omega), Finset.sum_add_distrib, hs]
      omega
private theorem sums (c : Selection) :
    (∑ r ∈ Finset.range 15, weight c r) + 6 = ∑ r ∈ Finset.range 15, roundE r := by
  have pair (j : Fin 6) : energy (c.mid j).1 false + energy (c.mid j).1 true = 17 :=
    (CodeW.Paired.steps _).1
  have e0 := pair 0
  have e1 := pair 1
  have e2 := pair 2
  have e3 := pair 3
  have e4 := pair 4
  have e5 := pair 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  change 0 + 8 + 9 + energy (c.mid 0).1 false + energy (c.mid 0).1 true +
    energy (c.mid 1).1 false + energy (c.mid 1).1 true +
    energy (c.mid 2).1 false + energy (c.mid 2).1 true +
    energy (c.mid 3).1 false + energy (c.mid 3).1 true +
    energy (c.mid 4).1 false + energy (c.mid 4).1 true +
    energy (c.mid 5).1 false + energy (c.mid 5).1 true + 17 + 6 = 142
  omega
theorem total (g : Item) :
    (∑ r ∈ Finset.range 15, charge g.c g.pos.U (g.owner r) r) + 6 =
      if g.pos.U = 16 ∧ pathFlags g.pos.U g.ch 1 = false then 522 else 521 := by
  rw [← rounds_total]
  unfold Item.owner charge rdCost
  simp only [Finset.sum_add_distrib]
  have h := sums g.c
  omega
theorem verify_cost (h : Hash) (B : Books) (gd : Item) (p : ParsedSig) :
    compBlocks h (verifyM B gd p) ≤ 526 + gd.pos.sh := by
  rw [verifyM]
  simp only [compBlocks_bind, compBlocks_pure, compBlocks_hQuery, blocks_rootN,
    climb_cost h (fun k i a b => blocks_wireBgsMerkle _ k i a b)]
  rw [cost_rounds h B gd p ROUNDS _ (by decide), HTPos.uLog]
  have he := smExtraAt_path gd.pos.U gd.ch
  have hc := total gd
  have hr := maskRounds_le gd.pos.U (pathFlags gd.pos.U gd.ch)
  unfold ROUNDS Item.owner at *
  omega
theorem whole_cost (h : Hash) (B : Books) (gd : Item) (p : ParsedSig) :
    1 + compBlocks h (verifyM B gd p) + (lyCost 0 + 5 + lyCost 1 +
      lyCost 2 + lyCost 3 - gd.pos.sh) ≤ 2258 := by
  have hf := verify_cost h B gd p
  have hs : gd.pos.sh ≤ 2 := by unfold HTPos.sh shallow; split_ifs <;> omega
  have ht := layers_total
  omega
end ShrincsGolfCandidate.S2769.PairedVerify
-- 2026-12-18, Kasimir. 2,753-byte executable, direct forward decoder.
namespace ShrincsGolfCandidate.CodeW.Paired
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.SelectorGate
def readRaw (x : Fin (2^99)) : Raw :=
  let a := peel 512 (peel 512 (peel 128 (peel 16 (peel 64 (peel 16
    (peel 16 (peel (64^6) (peel 4 (takeLow 512 512))))))))) x
  let b := a.2.2.2.2.2.2.2
  (a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,
    pairLeaf (chunks b.1),b.2)
def readChoices (p : Pieces) : Selection :=
  let x := p.2.2.2.1
  let m := channelsE (x.1,chunks x.2.1,chunks x.2.2.1,chunks x.2.2.2)
  ⟨p.1,p.2.1,p.2.2.1,m,p.2.2.2.2⟩
def readAll (a : BitVec 256) (h : allowed a) : Result :=
  let f := answerE a
  let g := gateE ⟨f.2.val,h⟩
  let b := arrange (readRaw f.1,g.1,extraE g.2)
  (slotE b.1,readChoices b.2.1,b.2.2)
theorem read_all_eq (a : BitVec 256) (h : allowed a) :
    readAll a h = decoded ⟨a,h⟩ := rfl
instance allowDec (a : BitVec 256) : Decidable (allowed a) := by
  unfold allowed accept valid
  infer_instance
def decode (a : BitVec 256) : Option (HTPos × Selection × Fin 98000) :=
  if h : allowed a then some (out (readAll a h)) else none
theorem decode_eq (a : BitVec 256) : decode a = dec a := by
  by_cases h : allowed a
  · rw [decode, dec, dif_pos h, dif_pos h, read_all_eq]; rfl
  · rw [decode, dec, dif_neg h, dif_neg h]
def decodeTarget (target : Nat → Nat) (a : BitVec 256) : Option PairedVerify.Item :=
  match decode a with
  | none => none
  | some (p,c,t) => if t.val = target p.lf3.val then some ⟨p,c⟩ else none
theorem target_eq (target : Nat → Nat) (p : HTPos) (c : Selection) (a : BitVec 256)
    (t : Fin 98000) (ht : target p.lf3.val = t.val) :
    decodeTarget target a = some ⟨p,c⟩ ↔ dec a = some (p,c,t) := by
  rw [decodeTarget, decode_eq]
  rcases dec a with _|⟨p',c',t'⟩
  · simp
  by_cases h : t'.val = target p'.lf3.val
  · simp only [if_pos h, Option.some.injEq, PairedVerify.Item.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,rfl,Fin.ext (h.trans ht)⟩
    · exact fun ⟨e,f,_⟩ => ⟨e,f⟩
  · simp only [if_neg h, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_iff]
    rintro ⟨rfl,rfl,rfl⟩
    exact h ht.symm
open scoped Classical
theorem target_count (target : Nat → Nat) (p : HTPos) (c : Selection)
    (ht : target p.lf3.val < 98000) :
    (Finset.univ.filter fun a => decodeTarget target a = some ⟨p,c⟩).card =
      p.slot * 271184 := by
  rw [← count_exact p c ⟨_,ht⟩]
  apply congrArg Finset.card
  exact Finset.filter_congr (fun a _ => target_eq target p c a ⟨_,ht⟩ rfl)
end ShrincsGolfCandidate.CodeW.Paired
-- 2026-12-18, Kasimir. Original 8/9 ordered middle distributions.
-- Lexicographic enumeration and rank repetition follow PiHiker's
-- CodeWBase (from matejbester #974, at 95b69c39d6fd).
namespace ShrincsGolfCandidate.S2769.PairedVerify
open ShrincsGolfCandidate.CodeW (cwList BookOK)
open ShrincsGolfCandidate.CodeW.Paired (Selection)
def wt8 : List Nat :=
  [7,5,4,4,5,5,8,9,6,6,6,6,6,6,8,7,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,8]
def wt9 : List Nat :=
  [6,6,6,7,8,10,6,5,5,5,5,7,10,6,4,4,4,4,5,7,7,5,4,4,4,4,6,6,4,4,4,4,5,6,4,4,4,5,6,4,4,6,7,5,6,7,7]
def expand (e : Nat) (ws : List Nat) :=
  ((cwList [8,8,6] e).zip ws).flatMap fun p => List.replicate p.2 p.1
theorem lengths : wt8.length = 42 ∧ wt9.length = 47 ∧ wt8.sum = 256 ∧ wt9.sum = 256 ∧
    (cwList [8,8,6] 8).length = 42 ∧ (cwList [8,8,6] 9).length = 47 := by decide +kernel
theorem book8 : BookOK [8,8,6] 8 256 (expand 8 wt8) := by decide +kernel
theorem book9 : BookOK [8,8,6] 9 256 (expand 9 wt9) := by decide +kernel
def books : Books where
  table e := if e = 8 then expand 8 wt8 else expand 9 wt9
  eight := book8
  nine := book9
def cell (v : List Nat) : BitVec 32 :=
  BitVec.ofNat 32 (v.getD 0 0 + v.getD 1 0 * 256 + v.getD 2 0 * 65536)
def unpack (c : BitVec 32) : List Nat :=
  [c.toNat % 256,c.toNat / 256 % 256,c.toNat / 65536 % 256]
theorem cell_ok : ∀ e ∈ [8,9], ∀ v ∈ books.table e, unpack (cell v) = v := by
  decide +kernel
def entries (e : Nat) := (books.table e).map cell
theorem packed_len : (entries 8).length = 256 ∧ (entries 9).length = 256 := by
  simp only [entries,List.length_map]
  exact ⟨books.eight.1,books.nine.1⟩
theorem packed_spec (e : Nat) (he : e ∈ [8,9]) (k : Fin 256) :
    unpack ((entries e).getD k.val 0) = (books.table e).getD k.val [] := by
  have hn : (books.table e).length = 256 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl
    · exact books.eight.1
    · exact books.nine.1
  have hk := k.isLt.trans_eq hn.symm
  have hp : k.val < (entries e).length := by simpa only [entries,List.length_map] using hk
  unfold entries at hp ⊢
  rw [List.getD_eq_getElem _ _ hp,List.getD_eq_getElem _ _ hk]
  rw [List.getElem_map]
  exact cell_ok e he _ (List.getElem_mem hk)
theorem packed_dispatch (g : Item) (r : Nat) (h : 2 ≤ r ∧ r < 14) :
    unpack ((entries (weight g.c r)).getD (midRank g.c r).val 0) = digits books g r := by
  rw [digits,if_pos h]
  apply packed_spec
  simp only [weight,if_pos h, CodeW.Paired.energy, List.mem_cons, List.not_mem_nil, or_false]
  split <;> omega
end ShrincsGolfCandidate.S2769.PairedVerify
-- 2026-12-18, Kasimir. 2,753-byte paired signer and common round checks.
-- Adapted from SkelScheme, SkelCorrFts and SkelCorrHt at 95b69c39d6fd
-- (PiHiker from matejbester #974). Reuses the unchanged owner functions.
namespace ShrincsGolfCandidate.S2769.PairedVerify
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireBgsGuard wireBgsMerge wireBgsPrf wireBgsMerkle)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range)
open ShrincsGolfCandidate.CodeW.Paired (Selection energy)
open ShrincsGolfCandidate.CodeW (wordsAt wordsAt_ok capsAt BookOK)
open Corr
def atOwner (U ow : Nat) (c : Selection) (r : Nat) :=
  if 2 ≤ r ∧ r < 14 then (books.table (weight c r)).getD (midRank c r).val []
  else (wordsAt U ow r).getD (edgeRank c r) []
private theorem owner_get {cs : List Nat} {e n : Nat} {w : List (List Nat)}
    (hw : BookOK cs e n w) (i : Nat) (hi : i < n) :
    let ds := w.getD i []
    ds.length = cs.length ∧ ds.sum = e ∧ ∀ d < ds.length, ds.getD d 0 ≤ cs.getD d 0 := by
  apply hw.2
  have he := hi.trans_eq hw.1.symm
  rw [List.getD_eq_getElem _ _ he]
  exact List.getElem_mem he
theorem atOwner_spec (U ow : Nat) (c : Selection) {r : Nat} (hr : r < 15) :
    let ds := atOwner U ow c r
    ds.length = (capsAt U ow r).length ∧ ds.sum = weight c r ∧
    ∀ d < ds.length, ds.getD d 0 ≤ (capsAt U ow r).getD d 0 := by
  by_cases h : 2 ≤ r ∧ r < 14
  · have hc : capsAt U ow r = [8,8,6] := by
      simp only [capsAt, CodeW.caps, if_neg (show r ≠ 1 by omega),
        if_neg (show r ≠ 0 by omega), if_pos h.2]
    have he : weight c r = 8 ∨ weight c r = 9 := by
      simp only [weight, if_pos h, energy]
      split <;> omega
    simp only [atOwner, if_pos h, hc]
    rcases he with he | he
    · rw [he]; exact owner_get books.eight _ (midRank c r).isLt
    · rw [he]; exact owner_get books.nine _ (midRank c r).isLt
  · simp only [atOwner, weight, if_neg h]
    apply owner_get (wordsAt_ok _ _ _ hr)
    unfold edgeRank roundN
    split_ifs <;> omega
def old (g : Item) : GoodDigest := ⟨g.pos,g.ch⟩
theorem rank_le (U ow : Nat) (c : Selection) {r : Nat} (hr : r < 15) (d : Nat) :
    (atOwner U ow c r).getD d 0 ≤ CodeW.capAt U ow r d := by
  by_cases hd : d < (atOwner U ow c r).length
  · exact (atOwner_spec U ow c hr).2.2 d hd
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
theorem head_bound (g : Item) (d : Nat) :
    (digits books g 0).getD d 0 ≤ cap 0 d :=
  rank_le g.pos.U (g.owner 0) g.c (r:=0) (by decide) d
def signRounds (seed : BitVec 128) (gd : Item) : Nat → List (Node × Node) → OracleComp HashSpec (List (Node × Node) × Node × List Node)
  | 0, tops => pure (tops, 0, [])
  | r + 1, tops => do
      let seeds ← if r = 14 then ftsSeedsM seed gd.pos.nat else pure []
      let mg ← ftsMergeRowM gd.pos.nat gd.pos.U r tops
      let os ← seqM (fun ow =>
        let ds := atOwner gd.pos.U ow gd.c r
        ftsOwnerM gd.pos.U seeds gd.pos.nat r tops mg (gd.ch.leaf r) ds ow) (nOwners gd.pos.U r) 0
      let o := os.getD (gd.owner r) ([], 0, [])
      let (t, g, eds) ← signRounds seed gd r (os.flatMap Prod.fst)
      pure (t, if r = 14 then o.2.1 else g, eds ++ o.2.2)
variable (h : Hash)
def own (seed : BitVec 128) (gd : Item) (r : Nat) (tops : List (Node × Node)) (ow : Nat) : List (Node × Node) × Node × List Node :=
  evalWithAnswerFn h (ftsOwnerM gd.pos.U (rowSeeds h seed (old gd) r) gd.pos.nat r tops (evalWithAnswerFn h (ftsMergeRowM gd.pos.nat gd.pos.U r tops)) (gd.ch.leaf r) (atOwner gd.pos.U ow gd.c r) ow)
def nextTops (seed : BitVec 128) (gd : Item) (r : Nat) (tops : List (Node × Node)) : List (Node × Node) :=
  ((List.range (nOwners gd.pos.U r)).map (own h seed gd r tops)).flatMap Prod.fst
theorem rounds_succ (seed : BitVec 128) (gd : Item) {r : Nat} (hr : r < 15) (tops : List (Node × Node)) :
    evalWithAnswerFn h (signRounds seed gd (r + 1) tops) =
      let o := own h seed gd r tops (gd.owner r)
      let R := evalWithAnswerFn h (signRounds seed gd r (nextTops h seed gd r tops))
      (R.1, if r = 14 then o.2.1 else R.2.1, R.2.2 ++ o.2.2) := by
  have ho : gd.owner r < nOwners gd.pos.U r := S2769.owner_lt_nOwners (U_pos _) gd.ch r hr
  have e : evalWithAnswerFn h (seqM (fun ow => ftsOwnerM gd.pos.U (rowSeeds h seed (old gd) r) gd.pos.nat r tops (evalWithAnswerFn h (ftsMergeRowM gd.pos.nat gd.pos.U r tops)) (gd.ch.leaf r) (atOwner gd.pos.U ow gd.c r) ow) (nOwners gd.pos.U r) 0) =
      (List.range (nOwners gd.pos.U r)).map (own h seed gd r tops) := eval_seqM_range h _ _
  unfold rowSeeds at e
  dsimp only [old] at e
  rw [signRounds]
  by_cases hr14 : r = 14
  · rw [if_pos hr14] at e ⊢
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, e, getD_map_range _ _ ho, nextTops]
  · rw [if_neg hr14] at e ⊢
    rw [evalWithAnswerFn_pure] at e
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, e, getD_map_range _ _ ho, nextTops]
theorem own_length (seed : BitVec 128) (gd : Item) (r : Nat) (tops : List (Node × Node)) (ow : Nat) :
    (own h seed gd r tops ow).2.2.length = roundL r - (if r = 0 then 3 else 0) := by
  rw [own, eval_owner]
  dsimp only
  by_cases hr : r = 0
  · subst r
    rw [show roundL 0 = 4 from rfl, eighth_stop h _ _ _ _ _ _ (S2769.leaf_lt gd.ch 0)]
    rfl
  · rw [if_neg hr, Nat.sub_zero]
    exact climb_length h hr _ (S2769.leaf_lt gd.ch r) _ le_rfl _
theorem rounds_length (seed : BitVec 128) (gd : Item) : ∀ n ≤ 15, ∀ tops,
    (evalWithAnswerFn h (signRounds seed gd n tops)).2.2.length = eOff n - 3
  | 0, _, _ => rfl
  | r + 1, hr, tops => by
    rw [rounds_succ h seed gd (by omega), edgeOff_succ r (by omega)]
    dsimp only
    rw [List.length_append, rounds_length seed gd r (by omega), own_length]
    by_cases h0 : r = 0
    · subst r; rfl
    · have h2 : ∀ i < 15, i ≠ 0 → 3 ≤ eOff i := by decide
      have := h2 r hr h0
      rw [if_neg h0]; omega
theorem own_in (seed : BitVec 128) (gd : Item) {r : Nat} (hr : r < 15) (tops : List (Node × Node)) (ow : Nat) :
    InStep1 (own h seed gd r tops ow).2.1 ∧ ∀ x ∈ (own h seed gd r tops ow).2.2, InChain x := by
  have hv := lvs_in h _ (rowSeeds_in h seed (old gd) r) gd.pos.nat gd.pos.U r ow tops (e := (atOwner gd.pos.U ow gd.c r).getD 2 0) (by rintro rfl; exact rank_le gd.pos.U ow gd.c hr 2)
  rw [own, eval_owner]
  constructor
  · dsimp only
    by_cases hi : gd.ch.leaf r < (lvs h (rowSeeds h seed (old gd) r) gd.pos.nat gd.pos.U r ow tops ((atOwner gd.pos.U ow gd.c r).getD 2 0)).length
    · rw [List.getD_eq_getElem _ _ hi]; exact (hv _ (List.getElem_mem hi)).2
    · rw [List.getD_eq_default _ _ (by omega)]; exact chain_step1 zero_chain
  · refine climb_in h (fun d _ => rank_le gd.pos.U ow gd.c hr d) (S2769.leaf_lt gd.ch r) (by rintro rfl; decide) _ le_rfl _ fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (hv y hy).1
theorem rounds_in (seed : BitVec 128) (gd : Item) : ∀ n ≤ 15, ∀ tops, InStep1 (evalWithAnswerFn h (signRounds seed gd n tops)).2.1 ∧
    ∀ x ∈ (evalWithAnswerFn h (signRounds seed gd n tops)).2.2, InChain x
  | 0, _, _ => ⟨chain_step1 zero_chain, fun _ hx => by cases hx⟩
  | r + 1, hr, tops => by
    obtain ⟨i1, i2⟩ := rounds_in seed gd r (by omega) (nextTops h seed gd r tops)
    obtain ⟨o1, o2⟩ := own_in h seed gd (r := r) (by omega) tops (gd.owner r)
    rw [rounds_succ h seed gd (by omega)]
    dsimp only
    constructor
    · split_ifs
      · exact o1
      · exact i1
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact i2 x hx
      · exact o2 x hx
theorem nextTops_getD (seed : BitVec 128) (gd : Item) {r : Nat} (hr : r ≠ 0)
    (tops : List (Node × Node)) {ow : Nat} (ho : ow < nOwners gd.pos.U r) :
    (nextTops h seed gd r tops).getD ow 0 =
      (own h seed gd r tops ow).1.getD 0 0 := by
  let f := own h seed gd r tops
  have he (i : Nat) : (f i).1 = [(f i).1.getD 0 0] := by
    unfold f
    rw [own, eval_owner]
    simp only [if_neg hr]
    rfl
  have singleton (xs : List Nat) :
      (xs.map f).flatMap Prod.fst = xs.map (fun i => (f i).1.getD 0 0) := by
    induction xs with
    | nil => rfl
    | cons i xs ih => rw [List.map_cons, List.flatMap_cons, ih, he i]; rfl
  rw [nextTops, singleton, getD_map_range _ _ ho]
end ShrincsGolfCandidate.S2769.PairedVerify
-- 2026-12-18, Kasimir. 2,753-byte paired signer and common round checks.
-- Adapted from SkelScheme, SkelCorrFts and SkelCorrHt at 95b69c39d6fd
-- (PiHiker from matejbester #974). Reuses the unchanged owner functions.
namespace ShrincsGolfCandidate.S2769.PairedVerify
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireBgsGuard wireBgsMerge wireBgsPrf wireBgsMerkle)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range getD_map_range)
open ShrincsGolfCandidate.CodeW.Paired (Selection energy)
open ShrincsGolfCandidate.CodeW (wordsAt wordsAt_ok capsAt BookOK)
open Corr
variable (h : Hash)
def verifyLeaf (gd : Item) (sg : ParsedSig) (r : Nat) (t : Node × Node) :
    OracleComp HashSpec Node :=
  if r = 14 then ftsChainM gd.pos.nat 14 (gd.owner 14) 2 (gd.ch.leaf r)
      (cap 14 2 - (digits books gd r).getD 2 0) ((digits books gd r).getD 2 0) sg.guard
  else ftsVerifyMergeM gd.pos.U gd.pos.nat r (gd.owner r) (gd.ch.leaf r) t
theorem verifyRounds_step (gd : Item) (sg : ParsedSig) (r : Nat) (t : Node × Node) :
    rounds books gd sg (r + 1) t =
    (verifyLeaf gd sg r t >>= fun nd =>
     ftsVerifyClimbM gd.pos.U gd.pos.nat r (gd.owner r) (sg.non 4) (digits books gd r)
       (fun d => sg.chainLike (1 + ftsEdgeOff r + d)) (roundL r) (gd.ch.leaf r) nd >>=
     fun pair => rounds books gd sg r pair) := by
  rw [rounds, verifyLeaf]; dsimp only; split_ifs <;> rfl
def inputs (seed : BitVec 128) (gd : Item) (r : Nat) (tops : List (Node × Node)) :
    List Node :=
  (lvs h (rowSeeds h seed (old gd) r) gd.pos.nat gd.pos.U r (gd.owner r) tops
    ((digits books gd r).getD 2 0)).map Prod.fst
theorem verifyLeaf_eq (seed : BitVec 128) (gd : Item) (sg : ParsedSig) {r : Nat}
    (hr : r < 15) (tops : List (Node × Node)) (t : Node × Node)
    (ht : r + 1 < 15 → t = tops.getD (gd.owner (r+1)) 0)
    (hg : r = 14 → sg.guard = (own h seed gd r tops (gd.owner r)).2.1) :
    evalWithAnswerFn h (verifyLeaf gd sg r t) = (inputs h seed gd r tops).getD (gd.ch.leaf r) 0 := by
  have ho : gd.owner r < nOwners gd.pos.U r := S2769.owner_lt_nOwners (U_pos _) gd.ch r hr
  have hlf := S2769.leaf_lt gd.ch r
  have hm (xs : List (Node × Node)) (i : Nat) : (xs.map Prod.fst).getD i 0 = (xs.getD i 0).1 :=
    List.getD_map (f := Prod.fst) (d := (0 : Node × Node)) ..
  rw [inputs, hm, verifyLeaf]
  split_ifs with h14
  · subst r
    rw [leaf_guard h _ tops _ hlf, hg rfl, own, eval_owner]; rfl
  · rw [leaf_merge h _ gd.pos tops _ (by omega) ho hlf, ht (by omega)]
    have : gd.owner (r + 1) = child r (gd.owner r) (gd.ch.leaf r) := by
      unfold Item.owner CodeW.Choice.leaf; rw [CodeW.owner, dif_pos hr, dif_pos hr]
    rw [this]
set_option maxHeartbeats 600000 in
theorem rounds_fwd (seed : BitVec 128) (gd : Item) (sg : ParsedSig) :
    ∀ n, 0 < n → n ≤ 15 → ∀ tops t, (n < 15 → t = tops.getD (gd.owner n) 0) →
    (n = 15 → sg.guard = (evalWithAnswerFn h (signRounds seed gd n tops)).2.1) →
    (∀ i < eOff n - 3, sg.chainLike (1 + (3 + i)) =
      (evalWithAnswerFn h (signRounds seed gd n tops)).2.2.getD i 0) →
    ∃ base, (evalWithAnswerFn h (signRounds seed gd n tops)).1 = nextTops h seed gd 0 base ∧
      (∀ j < 1, sg.chainLike (1 + (3 + j)) = (own h seed gd 0 base (gd.owner 0)).2.2.getD j 0) ∧
      evalWithAnswerFn h (rounds books gd sg n t) =
        evalWithAnswerFn h (ftsVerifyClimbM gd.pos.U gd.pos.nat 0 (gd.owner 0) (sg.non 4)
          (digits books gd 0) (fun d => sg.chainLike (1 + d)) 4 (gd.ch.leaf 0)
          ((inputs h seed gd 0 base).getD (gd.ch.leaf 0) 0))
  | 0, hn, _, _, _, _, _, _ => by omega
  | r + 1, _, hr, tops, t, ht, hg, he => by
    have hr' : r < 15 := hr
    have ho : gd.owner r < nOwners gd.pos.U r := S2769.owner_lt_nOwners (U_pos gd.pos) gd.ch r hr'
    have hlf := S2769.leaf_lt gd.ch r
    have hL := rounds_length h seed gd r (by omega) (nextTops h seed gd r tops)
    rw [rounds_succ h seed gd hr'] at hg he ⊢
    dsimp only at hg he ⊢
    have hleaf := verifyLeaf_eq h seed gd sg hr' tops t ht (fun h14 => by
      rw [hg (by omega), if_pos h14])
    rw [verifyRounds_step, evalWithAnswerFn_bind, hleaf, evalWithAnswerFn_bind]
    by_cases hz : r = 0
    · subst r
      simp only [signRounds, evalWithAnswerFn_pure, List.nil_append] at he ⊢
      rw [rounds, evalWithAnswerFn_pure]
      exact ⟨tops, rfl, fun j hj => he j hj, rfl⟩
    have hoff : 3 ≤ eOff r := (show ∀ k < 15, k ≠ 0 → 3 ≤ eOff k by decide) r hr' hz
    rw [edgeOff_succ r hr'] at he
    have hed : ∀ d < roundL r, sg.chainLike (1 + ftsEdgeOff r + d) =
        (own h seed gd r tops (gd.owner r)).2.2.getD d 0 := fun d hd => by
      rw [eOff_eq r hr', show 1 + eOff r + d = 1 + (3 + (eOff r - 3 + d)) by omega,
        he _ (by omega), List.getD_append_right _ _ _ _ (by rw [hL]; omega), hL, Nat.add_sub_cancel_left]
    refine rounds_fwd seed gd sg r (by omega) (by omega) (nextTops h seed gd r tops) _ ?_
      (by intro; omega) (fun i hi => by rw [he i (by omega), List.getD_append _ _ _ _ (by rw [hL]; exact hi)])
    intro _
    rw [nextTops_getD h seed gd hz _ ho]
    obtain ⟨d, hd⟩ : ∃ d, roundL r = d + 1 := ⟨roundL r - 1, by have := roundL_pos r; omega⟩
    have hc := climb_fwd h (U := gd.pos.U) (pos := gd.pos.nat) (ow := gd.owner r) hz (sg.non 4)
      (ds := digits books gd r) (fun j _ => rank_le gd.pos.U (gd.owner r) gd.c hr' j) hlf
      (fun j => sg.chainLike (1 + ftsEdgeOff r + j)) d (by omega) (inputs h seed gd r tops)
      (fun j hj => by rw [hed j (by omega), own, eval_owner, hd]; rfl)
    rw [← hd, Nat.sub_self, pow_zero, Nat.div_one] at hc
    rw [hc, own, eval_owner]
    dsimp only
    rw [if_neg hz]; rfl
theorem eighth_at (seed : BitVec 128) (gd : Item) (base : List (Node × Node))
    (q : Nat) (hq : q < 8) :
    (nextTops h seed gd 0 base).getD (8 * gd.owner 0 + q) 0 =
      (own h seed gd 0 base (gd.owner 0)).1.getD q 0 := by
  have ho : gd.owner 0 < nOwners gd.pos.U 0 := S2769.owner_lt_nOwners (U_pos _) gd.ch 0 (by decide)
  have he (i : Nat) : (own h seed gd 0 base i).1.length = 8 := by
    rw [own, eval_owner]; dsimp only; rw [List.length_map, List.length_range]; rfl
  rw [nextTops, List.flatMap_map, flat_eight _ 0 0 he _ _ _ (by rw [List.length_range]; exact ho) hq,
    List.getD_eq_getElem (List.range (nOwners gd.pos.U 0)) _ (by rw [List.length_range]; exact ho), List.getElem_range]
theorem verify_eighth (seed : BitVec 128) (gd : Item) (sg : ParsedSig)
    (hg : sg.guard = (evalWithAnswerFn h (signRounds seed gd 15 [])).2.1)
    (he : ∀ i < 43, sg.chainLike (1 + (3 + i)) =
      (evalWithAnswerFn h (signRounds seed gd 15 [])).2.2.getD i 0) :
    evalWithAnswerFn h (rounds books gd sg 15 0) =
    let q := gd.ch.leaf 0 / 2
    let p := (evalWithAnswerFn h (signRounds seed gd 15 [])).1.getD (8 * gd.owner 0 + q) 0
    evalWithAnswerFn h (ftsVerifyClimbM 16 gd.pos.nat 0 (gd.owner 0) (sg.non 4)
      (digits books gd 0) (fun d => sg.chainLike (1+d)) 3 q
      (chainNodeOf (h (wireEighthN gd.pos.nat (gd.owner 0) q (sg.non 4) p.1 p.2)))) := by
  obtain ⟨base, hb, hs, hv⟩ := rounds_fwd h seed gd sg 15 (by decide) le_rfl [] 0
    (by intro; omega) (fun _ => hg) he
  have hlf : gd.ch.leaf 0 < 16 := S2769.leaf_lt gd.ch 0
  have hq : gd.ch.leaf 0 / 2 < 8 := by omega
  rw [hv, hb]
  dsimp only
  rw [eighth_at h seed gd base _ hq, own, eval_owner]
  dsimp only
  rw [if_pos rfl, getD_map_range _ _ hq]
  exact eighth_fwd h gd.pos.U _ _ _ _ hlf _ (head_bound gd) _ _ (fun j hj => by
    rw [hs j hj, own, eval_owner]; rfl)
structure FMade (seed : BitVec 128) (gd : Item) (f : FtsOut) (q : VT × VT) : Prop where
  pair : PairGood h (ftsCtx gd.pos.nat (evalWithAnswerFn h (signRounds seed gd 15 [])).1
    (digits books gd 0)) (ftsShape gd.pos.uLog) (gd.pos.uLog + 3) q
  opened : f = openFts (old gd) q (evalWithAnswerFn h (signRounds seed gd 15 [])).2.1
    (evalWithAnswerFn h (signRounds seed gd 15 [])).2.2
theorem FMade.guard {h : Hash} {seed : BitVec 128} {gd : Item} {f : FtsOut} {q : VT × VT}
    (hm : FMade h seed gd f q) : f.guard = (evalWithAnswerFn h (signRounds seed gd 15 [])).2.1 := by
  rw [hm.opened, openFts]
theorem FMade.top {h : Hash} {seed : BitVec 128} {gd : Item} {f : FtsOut} {q : VT × VT}
    (hm : FMade h seed gd f q) : f.top = nodesOf q := by rw [hm.opened]; rfl
theorem own_fields (gd : Item) (q : VT × VT) (g : Node) (es : List Node) :
    let bs := route gd.pos.uLog (gd.owner 0) ++ route 3 (gd.ch.leaf 0 / 2)
    let o := openFts (old gd) q g es
    o.path = (openPair q bs).1.drop 3 ∧ o.nonce = (openPair q bs).2 ∧
    o.edges = [(savedPair q bs).getD 2 0, (savedPair q bs).getD 1 0, (savedPair q bs).getD 0 0] ++ es := Corr.openFts_fields (old gd) q g es
attribute [local irreducible] evalWithAnswerFn signRounds rounds eighthStart
set_option maxHeartbeats 600000 in
theorem fpath_spec {seed : BitVec 128} {gd : Item} {f : FtsOut} {q : VT × VT}
    (hm : FMade h seed gd f q) :
    f.path.length = gd.pos.uLog ∧ f.nonce < mNonce 4 ∧ (∀ x ∈ f.path, InMerkle x) ∧
    (∃ a b c, InChain a ∧ InChain b ∧ InChain c ∧ f.edges = [a,b,c] ++ (evalWithAnswerFn h (signRounds seed gd 15 [])).2.2) ∧
    ∀ sg : ParsedSig, sg.non 4 = f.nonce → sg.guard = f.guard →
      (∀ i < 46, sg.chainLike (1 + i) = f.edges.getD i 0) →
      (∀ j < gd.pos.uLog, ∀ cur, agree (ftsMod gd.pos.uLog j) cur (f.path.getD j 0) = true →
        sibAt gd.pos sg j cur = f.path.getD j 0) →
      evalWithAnswerFn h (verifyM books gd sg) = f.top := by
  have ho : gd.owner 0 < 2 ^ gd.pos.uLog := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hl : gd.ch.leaf 0 < 16 := S2769.leaf_lt gd.ch 0
  have hu : 0 < gd.pos.uLog := by unfold HTPos.uLog; omega
  have hb := cut_fts gd.pos.sh (sh_lt _) (gd.owner 0) ho
  obtain ⟨w,S,hw,hp,hS,hIn,hup⟩ := owner_path h _ _ _ hu hm.pair hb ho
  obtain ⟨p1,p2,ys,p3⟩ := hp (route 3 (gd.ch.leaf 0 / 2))
  obtain ⟨hwlen,hn,a,b,c,hopen,ha,hb,hc,hend⟩ := owner_guards h _ _ _ (q := gd.ch.leaf 0 / 2)
    (by omega) (head_bound gd) hw
  have fields := own_fields gd q (evalWithAnswerFn h (signRounds seed gd 15 [])).2.1
    (evalWithAnswerFn h (signRounds seed gd 15 [])).2.2
  dsimp only at fields
  have drop3 (xs : List Node) (hx : xs.length = 3) : (xs ++ S).drop 3 = S := by rw [← hx, List.drop_left]
  rw [← hm.opened, p1, p2, p3, hopen, drop3 _ hwlen] at fields
  obtain ⟨fp,fn,fe⟩ := fields
  change f.edges = [a,b,c] ++ _ at fe
  refine ⟨by rw [fp,hS], by rw [fn]; exact hn, by rw [fp]; exact hIn, ⟨a,b,c,ha,hb,hc,fe⟩, ?_⟩
  intro sg hnonce hg he hs
  rw [fe] at he
  rw [fp] at hs
  have eq := verify_eighth h seed gd sg (hg.trans hm.guard) (fun i hi => by
    rw [he _ (by omega), List.getD_append_right _ _ _ _ (by simp), show 3 + i - [a,b,c].length = i by simp])
  rw [hnonce, fn] at eq
  have er := hend (fun d => sg.chainLike (1+d)) (he 0 (by decide)) (he 1 (by decide)) (he 2 (by decide))
  dsimp only at er eq
  unfold eighthStart at er
  rw [← eq] at er
  have hup' := hup (sibAt gd.pos sg) (fun j hj cur hag => by
    rw [getD_map_range _ _ hj] at hag
    rw [Nat.zero_add]; exact hs j hj cur hag)
  rw [verifyM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery,
    show ROUNDS = 15 from rfl, er, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hm.top]
  exact hup'
end ShrincsGolfCandidate.S2769.PairedVerify
-- 2026-12-18, Kasimir. 2,753-byte paired signer and common round checks.
-- Adapted from UnsentBudCost at 95b69c39d6fd
-- (PiHiker from matejbester #974). Reuses the unchanged owner functions.
namespace ShrincsGolfCandidate.S2769.PairedVerify
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM compBlocks compBlocks_pure compBlocks_bind compBlocks_seqM)
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_bind)
open ShrincsGolfCandidate.CodeW (capAt)
open BudU
open scoped BigOperators
private theorem asList (f : Nat → Nat) (n : Nat) :
    (∑ i ∈ Finset.range n, f i) = ((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
private theorem owners_eq (U r : Nat) :
    (∑ i ∈ Finset.range (nOwners U r), owC U i r) = ownersC U r := by
  unfold ownersC
  split
  · exact asList _ _
  · rename_i h
    have hc (i d : Nat) : clC U i r d = clC U 0 r d := by
      induction d with
      | zero => rfl
      | succ d ih => simp only [clC, capAt, CodeW.capsAt, if_neg h, ih]
    have he (i : Nat) : owC U i r = owC U 0 r := by
      simp only [owC, lvC, hc i, capAt, CodeW.capsAt, if_neg (by decide : ¬ (14 : Nat) = 1)]
    rw [Finset.sum_congr rfl (fun i _ => he i), Finset.sum_const, Finset.card_range, smul_eq_mul]
private theorem branch_seed {α : Type} (r : Nat) (xs : OracleComp HashSpec (List Node))
    (f : List Node → OracleComp HashSpec α) :
    (if r = 14 then xs >>= f else pure [] >>= f) = ((if r = 14 then xs else pure []) >>= f) := by
  split <;> rfl
theorem cost_sign (h : Hash) (seed : BitVec 128) (gd : Item) : ∀ n ≤ 15, ∀ tops,
    compBlocks h (signRounds seed gd n tops) = ∑ r ∈ Finset.range n, roundC gd.pos.U r
  | 0, _, _ => rfl
  | r + 1, hr, tops => by
    rw [signRounds, branch_seed, compBlocks_bind, cost_seeds, compBlocks_bind, cost_ftsMergeRow,
      compBlocks_bind, compBlocks_seqM]
    simp only [Nat.zero_add]
    rw [Finset.sum_congr rfl fun j _ => cost_owner h gd.pos.U _ gd.pos.nat r tops _ _ _ j
        (rank_le gd.pos.U j gd.c hr), owners_eq, compBlocks_bind, compBlocks_pure,
      cost_sign h seed gd r (by omega), Finset.sum_range_succ, roundC]
    omega
theorem cost_allRounds (h : Hash) (seed : BitVec 128) (gd : Item) :
    compBlocks h (signRounds seed gd ROUNDS []) = rdC gd.pos.sh := cost_sign h seed gd 15 le_rfl []
theorem same_cost (h : Hash) (seed : BitVec 128) (gd : Item) :
    compBlocks h (signRounds seed gd ROUNDS []) = Next60.FS gd.pos.U :=
  (cost_allRounds h seed gd).trans (fts_nums gd.pos.sh (BudU.sh_lt _))
theorem plain_sign (seed : BitVec 128) (gd : Item) : ∀ n ≤ 15, ∀ tops, OnlyQueries Plain (signRounds seed gd n tops)
  | 0, _, _ => trivial
  | n + 1, hn, _ => by
    rw [signRounds, branch_seed]
    refine onlyQueries_bind ?_ fun _ => onlyQueries_bind (pl_ftsMergeRow _ _ _ _) fun _ =>
      onlyQueries_bind (pl_seq (fun _ => pl_owner _ _ _ _ _ _ _ _ _ hn) _ _) fun _ =>
        onlyQueries_bind (plain_sign seed gd n (by omega) _) fun _ => onlyQueries_pure _ _
    split
    · exact onlyQueries_bind (pl_seq (fun _ => pl_prf) _ _) fun _ => onlyQueries_pure _ _
    · exact onlyQueries_pure _ _
end ShrincsGolfCandidate.S2769.PairedVerify
-- Modified 2026-12-18. HT0 capacity for the 2753 signer.
namespace ShrincsGolfCandidate.S54F.Row.SelectorClip
open ShrincsGolfCandidate.S2769
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option Elab.async false
private theorem join {r : Row} {b : Digits} {k x y : Nat}
    (hx : r.count k b = x) (hy : r.count k (r.trim b (r.m+3-1-k)) = y) :
    r.count (k+1) b = x-y := by rw [count,hx,hy]
private theorem part0_000 : (built 0).count 6 (built 0).width =
    0x100000000000000000000000000000000000900000000000000000000000000000000002d0000000000000000000000000000000000a50000000000000000000000000000000001ef000000000000000000000000000000000507000000000000000000000000000000000bbb000000000000000000000000000000001923000000000000000000000000000000003246000000000000000000000000000000005ef600000000000000000000000000000000aaee00000000000000000000000000000001273e00000000000000000000000000000001ec12000000000000000000000000000000031ae200000000000000000000000000000004e11a000000000000000000000000000000077b4a0000000000000000000000000000000b38ef0000000000000000000000000000001080e700000000000000000000000000000017d6a300000000000000000000000000000021e02b0000000000000000000000000000002f6d09000000000000000000000000000000417e31000000000000000000000000000000594efd000000000000000000000000000000785f55000000000000000000000000000000a07f1c000000000000000000000000000000d3dafc000000000000000000000000000001150aac0000000000000000000000000000016720cc000000000000000000000000000001cdbc740000000000000000000000000000024d1c94000000000000000000000000000002ea3544000000000000000000000000000003aac7240000000000000000000000000000049578ed000000000000000000000000000005b1f35500000000000000000000000000000708ff69000000000000000000000000000008a4a78100000000000000000000000000000a905af300000000000000000000000000000cd914ab00000000000000000000000000000f8d84cf000000000000000000000000000012be3d970000000000000000000000000000167de38200000000000000000000000000001ae16112000000000000000000000000000020001e3a000000000000000000000000000025f43baa00000000000000000000000000002cdad226000000000000000000000000000034d4361600000000000000000000000000003e043f7e00000000000000000000000000004892968e000000000000000000000000000054ab04fb0000000000000000000000000000627dcc5300000000000000000000000000007240017f0000000000000000000000000000842beda70000000000000000000000000000988174ad0000000000000000000000000000af8681750000000000000000000000000000c98778280000000000000000000000000000e6d7ae98000000000000000000000000000107d1eae300000000000000000000000000012cd8e86b00000000000000000000000000015657e331000000000000000000000000000184c329990000000000000000000000000001b898b4950000000000000000000000000001f260c62d000000000000000000000000000232ae8e5200000000000000000000000000027a20d5e20000000000000000000000000002c962afbb0000000000000000000000000003212c2fb30000000000000000000000000003824327430000000000000000000000000003ed7be7ab000000000000000000000000000463ba094d0000000000000000000000000004e5f137f50000000000000000000000000005752603bc0000000000000000000000000006126eb62c0000000000000000000000000006bef42b4300000000000000000000000000077bf2adeb00000000000000000000000000084abad77500000000000000000000000000092cb2719d000000000000000000000000000a23555a95000000000000000000000000000b30366a8d000000000000000000000000000c55005a26000000000000000000000000000d9376a936000000000000000000000000000eed76853b000000000000000000000000001064f7aed30000000000000000000000000011fc0d5d870000000000000000000000000013b4e7212f000000000000000000000000001591d1c02d0000000000000000000000000017953811b50000000000000000000000000019c1a3d350000000000000000000000000001c19be78c0000000000000000000000000001ea051f563000000000000000000000000002158497e2b000000000000000000000000002444b24339000000000000000000000000002768bc2021000000000000000000000000002ac7ba41d5000000000000000000000000002e6523c12d0000000000000000000000000032449430fa000000000000000000000000003669cc1e8a000000000000000000000000003ad8b1837b000000000000000000000000003f955027b30000000000000000000000000044a3d9f24b000000000000000000000000004a08a72833000000000000000000000000004fc836974d0000000000000000000000000055e72dacb5000000000000000000000000005c6a5874e4000000000000000000000000006356a98454000000000000000000000000006ab139c74300000000000000000000000000727f48372b000000000000000000000000007ac639747d00000000000000000000000000838b974325000000000000000000000000008cd50fe8790000000000000000000000000096a875695100000000000000000000000000a10bbca72200000000000000000000000000ac04fc5b1200000000000000000000000000b79a6bee1700000000000000000000000000c3d2622d4f00000000000000000000000000d0b353d9db00000000000000000000000000de43d213a300000000000000000000000000ec8a889e8500000000000000000000000000fb8e3c018d000000000000000000000000010b55c77ff0000000000000000000000000011be81aeba0000000000000000000000000012d4c38516b000000000000000000000000013f89317eb30000000000000000000000000152a62560e90000000000000000000000000166aa3d3f11000000000000000000000000017b9ca9cdb1000000000000000000000000019184a01da900000000000000000000000001a86956668e00000000000000000000000001c05200ad3e00000000000000000000000001d945cd477f00000000000000000000000001f34be13d97000000000000000000000000020e6b548ae7000000000000000000000000022aab2e3eaf000000000000000000000000024812607e3d0000000000000000000000000266a7c469e500000000000000000000000002867215e63c00000000000000000000000002a777ef4b2c00000000000000000000000002c9bfc4fa9300000000000000000000000002ed4fe0e03b00000000000000000000000003122e5ddd15000000000000000000000000033861231fbd000000000000000000000000035feddf6c690000000000000000000000000388da04568100000000000000000000000003b32ac16e3a00000000000000000000000003dee4ff64aa000000000000000000000000040c0d5b28e7000000000000000000000000043aa82100df000000000000000000000000046ab947a0b3000000000000000000000000049c446b437b00000000000000000000000004cf4cc8c8750000000000000000000000000503d538d7bd0000000000000000000000000539e02b11c800000000000000000000000005716fa14cf800000000000000000000000005aa852ae4bb00000000000000000000000005e521e01dc30000000000000000000000000621465da301000000000000000000000000065ef2c01f29000000000000000000000000069e269ff6a100000000000000000000000006dee10d25d90000000000000000000000000721208b48260000000000000000000000000764e30dcb5500000000000000000000000007aa25f4544900000000000000000000000007f0e607591200000000000000000000000008391f74f4b30000000000000000000000000882cdcdf89500000000000000000000000008cdec033f6d000000000000000000000000091a7463452300000000000000000000000009686098071000000000000000000000000009b7a9a52fb10000000000000000000000000a0847e690b50000000000000000000000000a5a330eee140000000000000000000000000aad62271ca50000000000000000000000000b01cb8d76710000000000000000000000000b5764f5a6c90000000000000000000000000bae2368cfed0000000000000000000000000c05fb460bda0000000000000000000000000c5ee043499d0000000000000000000000000cb8c56e88510000000000000000000000000d139d2f70b60000000000000000000000000d6f59494e170000000000000000000000000dcbeadd66fd0000000000000000000000000e29426db5f50000000000000000000000000e874fe002770000000000000000000000000ee6028159c40000000000000000000000000f454909e7590000000000000000000000000fa511a12c5d000000000000000000000000100549e295380000000000000000000000001065dee26c4900000000000000000000000010c6bd3328790000000000000000000000001127d0eb1631000000000000000000000000118905aa590100000000000000000000000011ea46a1440e000000000000000000000000124b7e97072500000000000000000000000012ac97f0ae19000000000000000000000000130d7cb86fda000000000000000000000000136e16a54a7b00000000000000000000000013ce4f22e925000000000000000000000000142e0f59d0bd000000000000000000000000148d4037cfcb00000000000000000000000014ebca78adf8000000000000000000000000154996af174100000000000000000000000015a68d4dbec5000000000000000000000000160296b0b4dc000000000000000000000000165d9b26ebed00000000000000000000000016b782fbe741000000000000000000000000171036818ed900000000000000000000000017679e1a231500000000000000000000000017bda2424ac200000000000000000000000018122b9b35ed000000000000000000000000186522f4cfa100000000000000000000000018b67157f87e00000000000000000000000019060010c3df0000000000000000000000001953b8b8b10d000000000000000000000000199f8540d9c500000000000000000000000019e94ffc0f250000000000000000000000001a3103a8ddd00000000000000000000000001a768b7b71e70000000000000000000000001ab9d32753bb0000000000000000000000001afac6e8f6620000000000000000000000001b39538f119f0000000000000000000000001b756683c0d30000000000000000000000001baeedd560f30000000000000000000000001be5d83f27c50000000000000000000000001c1a15316eec0000000000000000000000001c4b94d9ad910000000000000000000000001c7a482a1bbd0000000000000000000000001ca620e0fabe0000000000000000000000001ccf118f7e370000000000000000000000001cf50da051c10000000000000000000000001d18095db7490000000000000000000000001d37f9f73a9d0000000000000000000000001d54d586f6e00000000000000000000000001d6e93166ae30000000000000000000000001d852aa2d9a70000000000000000000000001d98952134920000000000000000000000001da8cc818d270000000000000000000000001db5cbb20c570000000000000000000000001dbf8ea16dc70000000000000000000000001dc61240fdad0000000000000000000000001dc95486182c0000000000000000000000001dc9546b295d0000000000000000000000001dc611f02d790000000000000000000000001dbf8e1ab0de0000000000000000000000001db5caf54fef0000000000000000000000001da8cb8eb7150000000000000000000000001d9893f8236d0000000000000000000000001d85294364f50000000000000000000000001d6e918063500000000000000000000000001d54d3ba267f0000000000000000000000001d37f7f365330000000000000000000000001d1807229aa20000000000000000000000001cf50b2da60f0000000000000000000000001ccf0ee4f67b0000000000000000000000001ca61dfe453b0000000000000000000000001c7a450ee2750000000000000000000000001c4b918596cc0000000000000000000000001c1a11a41dc90000000000000000000000001be5d4783cd50000000000000000000000001baee9d47ade0000000000000000000000001b7562487d070000000000000000000000001b394f190d080000000000000000000000001afac237ce280000000000000000000000001ab9ce3aa6030000000000000000000000001a768652de9a0000000000000000000000001a30fe44077000000000000000000000000019e94a5a9bb5000000000000000000000000199f7f6273be0000000000000000000000001953b29d085d0000000000000000000000001905f9b78ee300000000000000000000000018b66ac0f4f700000000000000000000000018651c1fc3a400000000000000000000000018122487f0c800000000000000000000000017bd9af0a5d60000000000000000000000001767968a02a500000000000000000000000017102eb2e2ce00000000000000000000000016b77aeeabe3000000000000000000000000165d92db2a9100000000000000000000000016028e26848700000000000000000000000015a6848544c400000000000000000000000015498da887b600000000000000000000000014ebc1344c5c000000000000000000000000148d36b5ef65000000000000000000000000142e059ad50e00000000000000000000000013ce45274649000000000000000000000000136e0c6d857f000000000000000000000000130d72451f0700000000000000000000000012ac8d427934000000000000000000000000124b73aea7a400000000000000000000000011ea3b7f85420000000000000000000000001188fa5018350000000000000000000000001127c55942be00000000000000000000000010c6b16ac3cf0000000000000000000000001065d2e489ed00000000000000000000000010053db05ab70000000000000000000000000fa5053bd1340000000000000000000000000f453c72b4d20000000000000000000000000ee5f5b9aac80000000000000000000000000e8742e943550000000000000000000000000e293549641e0000000000000000000000000dcbdd8d10b50000000000000000000000000d6f4bce921b0000000000000000000000000d138f8bfdd70000000000000000000000000cb8b7a41d040000000000000000000000000c5ed253b3800000000000000000000000000c05ed33272e0000000000000000000000000bae153487050000000000000000000000000b5756a1f16e0000000000000000000000000b01bd1c593b0000000000000000000000000aad539aa8490000000000000000000000000a5a24693ea70000000000000000000000000a083929cce400000000000000000000000009b79ad387ee000000000000000000000000096851b3b4b4000000000000000000000000091a656e898500000000000000000000000008cddd0062f20000000000000000000000000882bebf49c50000000000000000000000000839105cc75f00000000000000000000000007f0d6e8057f00000000000000000000000007aa16d036400000000000000000000000000764d3e7410400000000000000000000000007211164b0ea00000000000000000000000006ded1e8e0fd000000000000000000000000069e17806226000000000000000000000000065ee3a796970000000000000000000000000621374e7e4100000000000000000000000005e512dcb00300000000000000000000000005aa76357b5c000000000000000000000000057160bc2e860000000000000000000000000539d1587cfc0000000000000000000000000503c67b028900000000000000000000000004cf3e21df1a000000000000000000000000049c35dd67a9000000000000000000000000046aaad4e8b3000000000000000000000000043a99cb76c7000000000000000000000000040bff24c9d800000000000000000000000003ded6ea201800000000000000000000000003b31ccf253e0000000000000000000000000388cc36db35000000000000000000000000035fe038814e000000000000000000000000033853a4772b0000000000000000000000000312210918b500000000000000000000000002ed42b7908b00000000000000000000000002c9b2c89e7400000000000000000000000002a76b214f7a00000000000000000000000002866577a57000000000000000000000000002669b572bc1000000000000000000000000024806257782000000000000000000000000022a9f2690dd000000000000000000000000020e5f81440700000000000000000000000001f34043580f00000000000000000000000001d93a65a9f000000000000000000000000001c046d02a6c00000000000000000000000001a85e5dbd52000000000000000000000000019179dff8ed000000000000000000000000017b9222c47600000000000000000000000001669fefd47f00000000000000000000000001529c120469000000000000000000000000013f7f588c13000000000000000000000000012d429a110c000000000000000000000000011bdeb792ae000000000000000000000000010b4c9f30a400000000000000000000000000fb854ecb7900000000000000000000000000ec81d67eea00000000000000000000000000de3b5af5d100000000000000000000000000d0ab17979b00000000000000000000000000c3ca608f5700000000000000000000000000b792a4ac8800000000000000000000000000abfd6f1e0000000000000000000000000000a1046907200000000000000000000000000096a15aefef000000000000000000000000008cce2e10a2000000000000000000000000008384ed796f000000000000000000000000007abfc7179b0000000000000000000000000072790c989f000000000000000000000000006aab342c2c000000000000000000000000006350d92646000000000000000000000000005c64bc82bb0000000000000000000000000055e1c54b63000000000000000000000000004fc300e2a3000000000000000000000000004a03a333a500000000000000000000000000449f06c9af000000000000000000000000003f90accffb000000000000000000000000003ad43cfb6a000000000000000000000000003665855f640000000000000000000000000032407a2f2f000000000000000000000000002e61356cff000000000000000000000000002ac3f687f900000000000000000000000000276521ea5b0000000000000000000000000024414078f3000000000000000000000000002154ff0507000000000000000000000000001e9d2db1c8000000000000000000000000001c16bf4e620000000000000000000000000019bec8a5b30000000000000000000000000017927fc4ab00000000000000000000000000158f3b384f0000000000000000000000000013b27144510000000000000000000000000011f9b71327000000000000000000000000001062bfe083000000000000000000000000000eeb5c1f06000000000000000000000000000d91789a00000000000000000000000000000c531d9407000000000000000000000000000b2e6de327000000000000000000000000000a21a60b6500000000000000000000000000092b1b58470000000000000000000000000008493af60b00000000000000000000000000077a890b2f0000000000000000000000000006bd9fd2e40000000000000000000000000006112eb8fe000000000000000000000000000573f977eb0000000000000000000000000004e4d73933000000000000000000000000000462b1b8fb0000000000000000000000000003ec846cfd0000000000000000000000000003815baf5f00000000000000000000000000032053edcb0000000000000000000000000002c898dd2200000000000000000000000000027964b21c000000000000000000000000000231ff5f1f0000000000000000000000000001f1bdd78f0000000000000000000000000001b80158d100000000000000000000000000018436b933000000000000000000000000000155d5bce300000000000000000000000000012c607117000000000000000000000000000107628d840000000000000000000000000000e670dc3e0000000000000000000000000000c928a80b0000000000000000000000000000af2f31130000000000000000000000000000983127d3000000000000000000000000000083e22e51000000000000000000000000000071fc5fa70000000000000000000000000000623fddbb0000000000000000000000000000547264f80000000000000000000000000000485ee5d400000000000000000000000000003dd523ed000000000000000000000000000034a95a8800000000000000000000000000002cb3e63e000000000000000000000000000025d0f3a400000000000000000000000000001fe032bc00000000000000000000000000001ac48efe00000000000000000000000000001663ebc9000000000000000000000000000012a6e50d00000000000000000000000000000f78940000000000000000000000000000000cc657af00000000000000000000000000000a7fa13d00000000000000000000000000000895c3a4000000000000000000000000000006fbc6cd000000000000000000000000000005a63dd70000000000000000000000000000048b206a000000000000000000000000000003a1a6f6000000000000000000000000000002e229c00000000000000000000000000000024602a2000000000000000000000000000001c7716200000000000000000000000000000161827d0000000000000000000000000000010ff83c000000000000000000000000000000cf35df0000000000000000000000000000009c2c9d000000000000000000000000000000744a370000000000000000000000000000005568e60000000000000000000000000000003dc07d0000000000000000000000000000002bd8b30000000000000000000000000000001e7cac00000000000000000000000000000014afde0000000000000000000000000000000da47500000000000000000000000000000008b34b000000000000000000000000000000055560000000000000000000000000000000031e9a00000000000000000000000000000001b98e00000000000000000000000000000000e416000000000000000000000000000000006c62000000000000000000000000000000002e6000000000000000000000000000000000114d000000000000000000000000000000000553000000000000000000000000000000000135000000000000000000000000000000000026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem part0_001 : (built 0).count 6 ((built 0).trim (built 0).width 2) =
    0x100000000000000000000000000000000000800000000000000000000000000000000002400000000000000000000000000000000007700000000000000000000000000000000013f0000000000000000000000000000000002db0000000000000000000000000000000005c7000000000000000000000000000000000a8c0000000000000000000000000000000011a4000000000000000000000000000000001b560000000000000000000000000000000027920000000000000000000000000000000035d700000000000000000000000000000000452b00000000000000000000000000000000542b000000000000000000000000000000006134000000000000000000000000000000006aa0000000000000000000000000000000006f12000000000000000000000000000000006dc00000000000000000000000000000000066a9000000000000000000000000000000005aa1000000000000000000000000000000004b2b000000000000000000000000000000003a2d000000000000000000000000000000002995000000000000000000000000000000001b07000000000000000000000000000000000f9a0000000000000000000000000000000007b70000000000000000000000000000000003150000000000000000000000000000000000e5000000000000000000000000000000000026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem part0_010 : (built 0).count 6 ((built 0).trim (built 0).width 1) =
    0x100000000000000000000000000000000000900000000000000000000000000000000002c00000000000000000000000000000000009a0000000000000000000000000000000001b0000000000000000000000000000000000408000000000000000000000000000000000881000000000000000000000000000000001036000000000000000000000000000000001c5e000000000000000000000000000000002e1600000000000000000000000000000000461c00000000000000000000000000000000648700000000000000000000000000000000888b00000000000000000000000000000000b05a00000000000000000000000000000000d92f00000000000000000000000000000000ff88000000000000000000000000000000011f8b00000000000000000000000000000001358b000000000000000000000000000000013e9d0000000000000000000000000000000139270000000000000000000000000000000125460000000000000000000000000000000104e900000000000000000000000000000000db9300000000000000000000000000000000adcc00000000000000000000000000000000805b00000000000000000000000000000000576e0000000000000000000000000000000035f3000000000000000000000000000000001d4f000000000000000000000000000000000d660000000000000000000000000000000004cc00000000000000000000000000000000012f000000000000000000000000000000000026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem part0_011 : (built 0).count 6 ((built 0).trim ((built 0).trim (built 0).width 1) 2) =
    0x100000000000000000000000000000000000800000000000000000000000000000000002300000000000000000000000000000000006e00000000000000000000000000000000011400000000000000000000000000000000024900000000000000000000000000000000043c000000000000000000000000000000000704000000000000000000000000000000000a8d000000000000000000000000000000000e8b00000000000000000000000000000000127b0000000000000000000000000000000015b700000000000000000000000000000000179c0000000000000000000000000000000017b90000000000000000000000000000000015f600000000000000000000000000000000129f000000000000000000000000000000000e4e0000000000000000000000000000000009c10000000000000000000000000000000005af0000000000000000000000000000000002a60000000000000000000000000000000000df000000000000000000000000000000000026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem part0_100 : (built 0).count 6 ((built 0).trim (built 0).width 0) =
    0x100000000000000000000000000000000000800000000000000000000000000000000002300000000000000000000000000000000007000000000000000000000000000000000012400000000000000000000000000000000028e000000000000000000000000000000000513000000000000000000000000000000000921000000000000000000000000000000000f1800000000000000000000000000000000172c000000000000000000000000000000002148000000000000000000000000000000002cfa00000000000000000000000000000000396d000000000000000000000000000000004577000000000000000000000000000000004fbe0000000000000000000000000000000056ed0000000000000000000000000000000059f40000000000000000000000000000000058460000000000000000000000000000000052010000000000000000000000000000000047f1000000000000000000000000000000003b6a000000000000000000000000000000002dfe0000000000000000000000000000000021250000000000000000000000000000000015fb000000000000000000000000000000000d250000000000000000000000000000000006da0000000000000000000000000000000002ed0000000000000000000000000000000000e7000000000000000000000000000000000026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem part0_101 : (built 0).count 6 ((built 0).trim ((built 0).trim (built 0).width 0) 2) =
    0x100000000000000000000000000000000000700000000000000000000000000000000001b00000000000000000000000000000000004c0000000000000000000000000000000000ab00000000000000000000000000000000014300000000000000000000000000000000020f0000000000000000000000000000000002f30000000000000000000000000000000003c00000000000000000000000000000000004420000000000000000000000000000000004540000000000000000000000000000000003ef00000000000000000000000000000000032e00000000000000000000000000000000023f000000000000000000000000000000000153000000000000000000000000000000000097000000000000000000000000000000000026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem part0_110 : (built 0).count 6 ((built 0).trim ((built 0).trim (built 0).width 0) 1) =
    0x100000000000000000000000000000000000800000000000000000000000000000000002300000000000000000000000000000000006f00000000000000000000000000000000011c00000000000000000000000000000000026b0000000000000000000000000000000004a20000000000000000000000000000000007f7000000000000000000000000000000000c760000000000000000000000000000000011ea0000000000000000000000000000000017d3000000000000000000000000000000001d710000000000000000000000000000000021e6000000000000000000000000000000002468000000000000000000000000000000002477000000000000000000000000000000002203000000000000000000000000000000001d72000000000000000000000000000000001781000000000000000000000000000000001115000000000000000000000000000000000b0f0000000000000000000000000000000006250000000000000000000000000000000002c00000000000000000000000000000000000e1000000000000000000000000000000000026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem part0_111 : (built 0).count 6 ((built 0).trim ((built 0).trim ((built 0).trim (built 0).width 0) 1) 2) =
    0x100000000000000000000000000000000000700000000000000000000000000000000001b00000000000000000000000000000000004b0000000000000000000000000000000000a500000000000000000000000000000000012f0000000000000000000000000000000001de00000000000000000000000000000000029300000000000000000000000000000000032200000000000000000000000000000000036200000000000000000000000000000000033f0000000000000000000000000000000002c100000000000000000000000000000000020800000000000000000000000000000000013e000000000000000000000000000000000091000000000000000000000000000000000026000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by decide +kernel
private theorem absorb0 : (built 0).count ((built 0).m+3) (built 0).width =
    0x100000000000000000000000000000000000900000000000000000000000000000000002d0000000000000000000000000000000000a50000000000000000000000000000000001ef000000000000000000000000000000000507000000000000000000000000000000000bbb000000000000000000000000000000001923000000000000000000000000000000003246000000000000000000000000000000005ef600000000000000000000000000000000aaee00000000000000000000000000000001273e00000000000000000000000000000001ec12000000000000000000000000000000031ae200000000000000000000000000000004e11a000000000000000000000000000000077b4a0000000000000000000000000000000b38ef0000000000000000000000000000001080e700000000000000000000000000000017d6a300000000000000000000000000000021e02b0000000000000000000000000000002f6d09000000000000000000000000000000417e31000000000000000000000000000000594efd000000000000000000000000000000785f55000000000000000000000000000000a07f1c000000000000000000000000000000d3dafc000000000000000000000000000001150aac0000000000000000000000000000016720cc000000000000000000000000000001cdbc740000000000000000000000000000024d1c94000000000000000000000000000002ea3544000000000000000000000000000003aac7240000000000000000000000000000049578ed000000000000000000000000000005b1f35500000000000000000000000000000708ff69000000000000000000000000000008a4a78100000000000000000000000000000a905af300000000000000000000000000000cd914ab00000000000000000000000000000f8d84cf000000000000000000000000000012be3d970000000000000000000000000000167de38200000000000000000000000000001ae16112000000000000000000000000000020001e3a000000000000000000000000000025f43baa00000000000000000000000000002cdad226000000000000000000000000000034d4361600000000000000000000000000003e043f7e00000000000000000000000000004892968e000000000000000000000000000054ab04fb0000000000000000000000000000627dcc5300000000000000000000000000007240017f0000000000000000000000000000842beda70000000000000000000000000000988174ad0000000000000000000000000000af8681750000000000000000000000000000c98778280000000000000000000000000000e6d7ae98000000000000000000000000000107d1eae300000000000000000000000000012cd8e86b00000000000000000000000000015657e331000000000000000000000000000184c329990000000000000000000000000001b898b4950000000000000000000000000001f260c62d000000000000000000000000000232ae8e5200000000000000000000000000027a20d5e20000000000000000000000000002c962afbb0000000000000000000000000003212c2fb30000000000000000000000000003824327430000000000000000000000000003ed7be7ab000000000000000000000000000463ba094d0000000000000000000000000004e5f137f50000000000000000000000000005752603bc0000000000000000000000000006126eb62c0000000000000000000000000006bef42b4300000000000000000000000000077bf2adeb00000000000000000000000000084abad77500000000000000000000000000092cb2719d000000000000000000000000000a23555a95000000000000000000000000000b30366a8d000000000000000000000000000c55005a26000000000000000000000000000d9376a936000000000000000000000000000eed76853b000000000000000000000000001064f7aed30000000000000000000000000011fc0d5d870000000000000000000000000013b4e7212f000000000000000000000000001591d1c02d0000000000000000000000000017953811b50000000000000000000000000019c1a3d350000000000000000000000000001c19be78c0000000000000000000000000001ea051f563000000000000000000000000002158497e2b000000000000000000000000002444b24339000000000000000000000000002768bc2021000000000000000000000000002ac7ba41d5000000000000000000000000002e6523c12d0000000000000000000000000032449430fa000000000000000000000000003669cc1e8a000000000000000000000000003ad8b1837b000000000000000000000000003f955027b30000000000000000000000000044a3d9f24b000000000000000000000000004a08a72833000000000000000000000000004fc836974d0000000000000000000000000055e72dacb5000000000000000000000000005c6a5874e4000000000000000000000000006356a98454000000000000000000000000006ab139c74300000000000000000000000000727f48372b000000000000000000000000007ac639747d00000000000000000000000000838b974325000000000000000000000000008cd50fe8790000000000000000000000000096a875695100000000000000000000000000a10bbca72200000000000000000000000000ac04fc5b1200000000000000000000000000b79a6bee1700000000000000000000000000c3d2622d4f00000000000000000000000000d0b353d9db00000000000000000000000000de43d213a300000000000000000000000000ec8a889e8500000000000000000000000000fb8e3c018d000000000000000000000000010b55c77ff0000000000000000000000000011be81aeba0000000000000000000000000012d4c38516b000000000000000000000000013f89317eb30000000000000000000000000152a62560e90000000000000000000000000166aa3d3f11000000000000000000000000017b9ca9cdb1000000000000000000000000019184a01da900000000000000000000000001a86956668e00000000000000000000000001c05200ad3e00000000000000000000000001d945cd477f00000000000000000000000001f34be13d97000000000000000000000000020e6b548ae7000000000000000000000000022aab2e3eaf000000000000000000000000024812607e3d0000000000000000000000000266a7c469e500000000000000000000000002867215e63c00000000000000000000000002a777ef4b2c00000000000000000000000002c9bfc4fa9300000000000000000000000002ed4fe0e03b00000000000000000000000003122e5ddd15000000000000000000000000033861231fbd000000000000000000000000035feddf6c690000000000000000000000000388da04568100000000000000000000000003b32ac16e3a00000000000000000000000003dee4ff64aa000000000000000000000000040c0d5b28e7000000000000000000000000043aa82100df000000000000000000000000046ab947a0b3000000000000000000000000049c446b437b00000000000000000000000004cf4cc8c8750000000000000000000000000503d538d7bd0000000000000000000000000539e02b11c800000000000000000000000005716fa14cf800000000000000000000000005aa852ae4bb00000000000000000000000005e521e01dc30000000000000000000000000621465da301000000000000000000000000065ef2c01f29000000000000000000000000069e269ff6a100000000000000000000000006dee10d25d90000000000000000000000000721208b48260000000000000000000000000764e30dcb5500000000000000000000000007aa25f4544900000000000000000000000007f0e607591200000000000000000000000008391f74f4b30000000000000000000000000882cdcdf89500000000000000000000000008cdec033f6d000000000000000000000000091a7463452300000000000000000000000009686098071000000000000000000000000009b7a9a52fb10000000000000000000000000a0847e690b50000000000000000000000000a5a330eee140000000000000000000000000aad62271ca50000000000000000000000000b01cb8d76710000000000000000000000000b5764f5a6c90000000000000000000000000bae2368cfed0000000000000000000000000c05fb460bda0000000000000000000000000c5ee043499d0000000000000000000000000cb8c56e88510000000000000000000000000d139d2f70b60000000000000000000000000d6f59494e170000000000000000000000000dcbeadd66fd0000000000000000000000000e29426db5f50000000000000000000000000e874fe002770000000000000000000000000ee6028159c40000000000000000000000000f454909e7590000000000000000000000000fa511a12c5d000000000000000000000000100549e295380000000000000000000000001065dee26c4900000000000000000000000010c6bd3328790000000000000000000000001127d0eb1631000000000000000000000000118905aa590100000000000000000000000011ea46a1440e000000000000000000000000124b7e97072500000000000000000000000012ac97f0ae19000000000000000000000000130d7cb86fda000000000000000000000000136e16a54a7b00000000000000000000000013ce4f22e925000000000000000000000000142e0f59d0bd000000000000000000000000148d4037cfcb00000000000000000000000014ebca78adf8000000000000000000000000154996af174100000000000000000000000015a68d4dbec5000000000000000000000000160296b0b4dc000000000000000000000000165d9b26ebed00000000000000000000000016b782fbe741000000000000000000000000171036818ed900000000000000000000000017679e1a231500000000000000000000000017bda2424ac200000000000000000000000018122b9b35ed000000000000000000000000186522f4cfa100000000000000000000000018b67157f87e00000000000000000000000019060010c3df0000000000000000000000001953b8b8b10d000000000000000000000000199f8540d9c500000000000000000000000019e94ffc0f250000000000000000000000001a3103a8ddd00000000000000000000000001a768b7b71e70000000000000000000000001ab9d32753bb0000000000000000000000001afac6e8f6620000000000000000000000001b39538f119f0000000000000000000000001b756683c0d30000000000000000000000001baeedd560f30000000000000000000000001be5d83f27c50000000000000000000000001c1a15316eec0000000000000000000000001c4b94d9ad910000000000000000000000001c7a482a1bbd0000000000000000000000001ca620e0fabe0000000000000000000000001ccf118f7e370000000000000000000000001cf50da051c10000000000000000000000001d18095db7490000000000000000000000001d37f9f73a9d0000000000000000000000001d54d586f6e00000000000000000000000001d6e93166ae30000000000000000000000001d852aa2d9a70000000000000000000000001d98952134920000000000000000000000001da8cc818d270000000000000000000000001db5cbb20c570000000000000000000000001dbf8ea16dc70000000000000000000000001dc61240fdad0000000000000000000000001dc95486182c0000000000000000000000001dc9546b295d0000000000000000000000001dc611f02d790000000000000000000000001dbf8e1ab0de0000000000000000000000001db5caf54fef0000000000000000000000001da8cb8eb7150000000000000000000000001d9893f8236d0000000000000000000000001d85294364f50000000000000000000000001d6e918063500000000000000000000000001d54d3ba267f0000000000000000000000001d37f7f365330000000000000000000000001d1807229aa20000000000000000000000001cf50b2da60f0000000000000000000000001ccf0ee4f67b0000000000000000000000001ca61dfe453b0000000000000000000000001c7a450ee2750000000000000000000000001c4b918596cc0000000000000000000000001c1a11a41dc90000000000000000000000001be5d4783cd50000000000000000000000001baee9d47ade0000000000000000000000001b7562487d070000000000000000000000001b394f190d080000000000000000000000001afac237ce280000000000000000000000001ab9ce3aa6030000000000000000000000001a768652de9a0000000000000000000000001a30fe44077000000000000000000000000019e94a5a9bb5000000000000000000000000199f7f6273be0000000000000000000000001953b29d085d0000000000000000000000001905f9b78ee300000000000000000000000018b66ac0f4f700000000000000000000000018651c1fc3a400000000000000000000000018122487f0c800000000000000000000000017bd9af0a5d60000000000000000000000001767968a02a500000000000000000000000017102eb2e2ce00000000000000000000000016b77aeeabe3000000000000000000000000165d92db2a9100000000000000000000000016028e26848700000000000000000000000015a6848544c400000000000000000000000015498da887b600000000000000000000000014ebc1344c5c000000000000000000000000148d36b5ef65000000000000000000000000142e059ad50e00000000000000000000000013ce45274649000000000000000000000000136e0c6d857f000000000000000000000000130d72451f0700000000000000000000000012ac8d427934000000000000000000000000124b73aea7a400000000000000000000000011ea3b7f85420000000000000000000000001188fa5018350000000000000000000000001127c55942be00000000000000000000000010c6b16ac3cf0000000000000000000000001065d2e489ed00000000000000000000000010053db05ab70000000000000000000000000fa5053bd1340000000000000000000000000f453c72b4d20000000000000000000000000ee5f5b9aac80000000000000000000000000e8742e943550000000000000000000000000e293549641e0000000000000000000000000dcbdd8d10b50000000000000000000000000d6f4bce921b0000000000000000000000000d138f8bfdd70000000000000000000000000cb8b7a41d040000000000000000000000000c5ed253b3800000000000000000000000000c05ed33272e0000000000000000000000000bae153487050000000000000000000000000b5756a1f16e0000000000000000000000000b01bd1c593b0000000000000000000000000aad539aa8490000000000000000000000000a5a24693ea70000000000000000000000000a083929cce400000000000000000000000009b79ad387ee000000000000000000000000096851b3b4b4000000000000000000000000091a656e898500000000000000000000000008cddd0062f20000000000000000000000000882bebf49c50000000000000000000000000839105cc75f00000000000000000000000007f0d6e8057f00000000000000000000000007aa16d036400000000000000000000000000764d3e7410400000000000000000000000007211164b0ea00000000000000000000000006ded1e8e0fd000000000000000000000000069e17806226000000000000000000000000065ee3a796970000000000000000000000000621374e7e4100000000000000000000000005e512dcb00300000000000000000000000005aa76357b5c000000000000000000000000057160bc2e860000000000000000000000000539d1587cfc0000000000000000000000000503c67b028900000000000000000000000004cf3e21df1a000000000000000000000000049c35dd67a9000000000000000000000000046aaad4e8b3000000000000000000000000043a99cb76c7000000000000000000000000040bff24c9d800000000000000000000000003ded6ea201800000000000000000000000003b31ccf253e0000000000000000000000000388cc36db35000000000000000000000000035fe038814e000000000000000000000000033853a4772b0000000000000000000000000312210918b500000000000000000000000002ed42b7908b00000000000000000000000002c9b2c89e7400000000000000000000000002a76b214f7a00000000000000000000000002866577a57000000000000000000000000002669b572bc1000000000000000000000000024806257782000000000000000000000000022a9f2690dd000000000000000000000000020e5f81440700000000000000000000000001f34043580f00000000000000000000000001d93a65a9f000000000000000000000000001c046d02a6c00000000000000000000000001a85e5dbd52000000000000000000000000019179dff8ed000000000000000000000000017b9222c47600000000000000000000000001669fefd47f00000000000000000000000001529c120469000000000000000000000000013f7f588c13000000000000000000000000012d429a110c000000000000000000000000011bdeb792ae000000000000000000000000010b4c9f30a400000000000000000000000000fb854ecb7900000000000000000000000000ec81d67eea00000000000000000000000000de3b5af5d100000000000000000000000000d0ab17979b00000000000000000000000000c3ca608f5700000000000000000000000000b792a4ac8800000000000000000000000000abfd6f1e0000000000000000000000000000a1046907200000000000000000000000000096a15aefef000000000000000000000000008cce2e10a2000000000000000000000000008384ed796f000000000000000000000000007abfc7179b0000000000000000000000000072790c989f000000000000000000000000006aab342c2c000000000000000000000000006350d92646000000000000000000000000005c64bc82bb0000000000000000000000000055e1c54b63000000000000000000000000004fc300e2a3000000000000000000000000004a03a333a500000000000000000000000000449f06c9af000000000000000000000000003f90accffb000000000000000000000000003ad43cfb6a000000000000000000000000003665855f640000000000000000000000000032407a2f2f000000000000000000000000002e61356cff000000000000000000000000002ac3f687f900000000000000000000000000276521ea5b0000000000000000000000000024414078f3000000000000000000000000002154ff0507000000000000000000000000001e9d2db1c8000000000000000000000000001c16bf4e620000000000000000000000000019bec8a5b30000000000000000000000000017927fc4ab00000000000000000000000000158f3b384f0000000000000000000000000013b27144510000000000000000000000000011f9b71327000000000000000000000000001062bfe083000000000000000000000000000eeb5c1f06000000000000000000000000000d91789a00000000000000000000000000000c531d9407000000000000000000000000000b2e6de327000000000000000000000000000a21a60b6500000000000000000000000000092b1b58470000000000000000000000000008493af60b00000000000000000000000000077a890b2f0000000000000000000000000006bd9fd2e40000000000000000000000000006112eb8fe000000000000000000000000000573f977eb0000000000000000000000000004e4d73933000000000000000000000000000462b1b8fb0000000000000000000000000003ec846cfd0000000000000000000000000003815baf5f00000000000000000000000000032053edcb0000000000000000000000000002c898dd2200000000000000000000000000027964b21c000000000000000000000000000231ff5f1f0000000000000000000000000001f1bdd78f0000000000000000000000000001b80158d100000000000000000000000000018436b933000000000000000000000000000155d5bce300000000000000000000000000012c607117000000000000000000000000000107628d840000000000000000000000000000e670dc3e0000000000000000000000000000c928a80b0000000000000000000000000000af2f31130000000000000000000000000000983127d3000000000000000000000000000083e22e51000000000000000000000000000071fc5fa70000000000000000000000000000623fddbb0000000000000000000000000000547264f80000000000000000000000000000485ee5d400000000000000000000000000003dd523ed000000000000000000000000000034a95a8800000000000000000000000000002cb3e63e000000000000000000000000000025d0f3a400000000000000000000000000001fe032bc00000000000000000000000000001ac48efe00000000000000000000000000001663ebc9000000000000000000000000000012a6e50d00000000000000000000000000000f78940000000000000000000000000000000cc657ae00000000000000000000000000000a7fa13400000000000000000000000000000895c378000000000000000000000000000006fbc631000000000000000000000000000005a63c170000000000000000000000000000048b1c1b000000000000000000000000000003a19d8e000000000000000000000000000002e2172700000000000000000000000000000245e0dc000000000000000000000000000001c7387a0000000000000000000000000000016128d80000000000000000000000000000010f7370000000000000000000000000000000ce7c110000000000000000000000000000009b36420000000000000000000000000000007313ed00000000000000000000000000000053f5070000000000000000000000000000003c18080000000000000000000000000000002a0b380000000000000000000000000000001c9f1300000000000000000000000000000012da0d0000000000000000000000000000000bee280000000000000000000000000000000730b7000000000000000000000000000000041463000000000000000000000000000000022522000000000000000000000000000000010590000000000000000000000000000000006d0000000000000000000000000000000000258000000000000000000000000000000000098f000000000000000000000000000000000161000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  (join (join (join part0_000 part0_001) (join part0_010 part0_011)) (join (join part0_100 part0_101) (join part0_110 part0_111)))
def r : Row := ⟨0,12,448⟩
def raw := 3829743307771588841632157288220678
def passed := 3829672622566458744556246178230970
def regular := 3793529801681412877803423456124974
def goodLimit := 3812140923951249554050158516595429
theorem raw_count : r.totalWords.card = raw := by
  rw [total_eq]
  decide +kernel
theorem pass_count : r.goodWords.card = passed := by
  rw [good_eq, reuse r (built 0) (by decide) (by decide) (by decide) (by decide), absorb0]
  decide +kernel
theorem good_subset : r.goodWords ⊆ r.totalWords := by
  intro w hw
  exact (r.mem_total w).mpr ((r.mem_good w).mp hw).1
def short (i : Nat) := if i = 20 then 53 else r.width i
def ordinary := (r.box short).filter fun w => r.weight w = r.target
def lastBlock := r.totalWords \ ordinary
theorem shorter : ∀ i < r.size, short i ≤ r.width i := by decide +kernel
private theorem box_mono (row : Row) (b : Digits)
    (h : ∀ i < row.size, b i ≤ row.width i) : row.box b ⊆ row.box row.width := by
  intro w hw
  change w ∈ row.box b at hw
  change w ∈ row.box row.width
  have hw' := (row.mem_box b w).mp hw
  apply (row.mem_box row.width w).mpr
  exact fun i hi => (hw' i hi).trans_le (h i hi)
theorem smaller_box : r.box short ⊆ r.box r.width :=
  box_mono r short shorter
theorem prefix_count : ordinary.card = regular := by
  have sm := (card_le_card smaller_box).trans_lt r.box_small
  unfold ordinary
  rw [← extract _ sm r.target r.weight, box_series]
  decide +kernel
theorem prefix_sub : ordinary ⊆ r.totalWords := by
  intro w hw
  obtain ⟨h,e⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨smaller_box h,e⟩
theorem block_card : lastBlock.card = 36213506090175963828733832095704 := by
  rw [lastBlock, card_sdiff_of_subset prefix_sub, raw_count, prefix_count]
  decide +kernel
theorem block_passes : lastBlock ⊆ r.goodWords := by
  intro w hw
  obtain ⟨h,hn⟩ := mem_sdiff.mp hw
  have hv := (r.mem_total w).mp h
  have hh : 53 ≤ r.vec w 20 := by
    by_contra hlo
    apply hn
    refine mem_filter.mpr ⟨(r.mem_box short w).mpr ?_, (mem_filter.mp h).2⟩
    intro i hi
    by_cases e : i = 20
    · subst i; exact Nat.lt_of_not_ge hlo
    · simpa only [short, if_neg e] using hv.1 i hi
  refine (r.mem_good w).mpr ⟨hv,?_⟩
  have he : ∀ p < r.m + 3, r.cap 20 p ≤ 9 := by decide +kernel
  intro p hp
  exact ⟨20, by decide, (he p hp).trans ((by decide : 9 ≤ 53).trans hh)⟩
theorem thresholds : regular ≤ goodLimit ∧ goodLimit ≤ N_HTX 0 ∧ N_HTX 0 ≤ raw ∧
    passed - (raw - goodLimit) = N_SKIP 0 ∧
    N_HTX 0 - goodLimit = 9969309296579640265118134616 ∧
    (N_HTX 0 - N_SKIP 0) * 10^7 ≤ Match2769.q 0 * N_HTX 0 ∧
    2^150 * (N_HTX 0 - N_SKIP 0)^14 < N_HTX 0^14 := by decide +kernel
theorem cuts_exist :
    ∃ remove skip : Finset r.Vec, remove ⊆ skip ∧ skip ⊆ lastBlock ∧
      (r.totalWords \ remove).card = N_HTX 0 ∧ (r.goodWords \ skip).card = N_SKIP 0 ∧
      r.goodWords \ skip ⊆ r.totalWords \ remove := by
  obtain ⟨skip,hs,cs⟩ := exists_subset_card_eq
    (show raw - goodLimit ≤ lastBlock.card by rw [block_card]; decide)
  obtain ⟨remove,hr,cr⟩ := exists_subset_card_eq
    (show raw - N_HTX 0 ≤ skip.card by rw [cs]; decide)
  have gs := hs.trans block_passes
  have tr := (hr.trans gs).trans good_subset
  refine ⟨remove,skip,hr,hs,?_,?_,?_⟩
  · rw [card_sdiff_of_subset tr,raw_count,cr]; decide
  · rw [card_sdiff_of_subset gs,pass_count,cs]; decide
  · intro w hw
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨good_subset hw, fun hh => hn (hr hh)⟩
theorem calls : 21 * (54 - 1) - 12 = 1101 ∧
    htN 0 * 1101 + 154 + 5625 = htN 0 * (21 * (54 - 1) - 1) + 147 ∧
    P_F ^ 306 * 2 ^ 126 ≤ 2 ^ (256 * 154) := by decide +kernel
end ShrincsGolfCandidate.S54F.Row.SelectorClip
-- 2026-12-18, Kasimir. 2,753-byte HT0 ranking, two shortened halves.
-- Adapted from BudCode.splitCut_bij at 95b69c39d6fd (PiHiker from matejbester #974).
namespace ShrincsGolfCandidate.S2769.Duplex
open ShrincsGolfCandidate.S2795.WotsCode (find find_bij find_succ)
open Bud (unrankCut_bij CutOK)
open Finset
abbrev Pair := List Nat × List Nat
def block (w t h u g V j : Nat) := cntCut w t h j * cntCut w u g (V-j)
def count (w t h u g V : Nat) := ∑ j ∈ range (V+1), block w t h u g V j
def unrank (w t h u g V i : Nat) : Pair :=
  let x := find (block w t h u g V) V 0 i
  let m := cntCut w u g (V-x.1)
  (unrankCut w t h x.1 (x.2 / m), unrankCut w u g (V-x.1) (x.2 % m))
def ok (w t h u g V : Nat) (p : Pair) : Prop :=
  CutOK w t h p.1.sum p.1 ∧ CutOK w u g p.2.sum p.2 ∧ p.1.sum + p.2.sum = V
theorem bij (w t h u g V : Nat) (ht : t ≤ h) (hu : u ≤ g) :
    Set.BijOn (unrank w t h u g V) (Set.Iio (count w t h u g V))
      {p | ok w t h u g V p} := by
  let c := block w t h u g V
  have F := (find_bij c (V+1)).congr (f₂ := find c V 0) fun i hi => by
    rw [find_succ c V 0 i (by simpa only [Nat.zero_add, Set.mem_Iio] using hi)]
  have left := fun d => unrankCut_bij w t h d ht
  have right := fun d => unrankCut_bij w u g d hu
  unfold unrank count
  change Set.BijOn (fun i => let x := find c V 0 i
      let m := cntCut w u g (V-x.1)
      (unrankCut w t h x.1 (x.2/m), unrankCut w u g (V-x.1) (x.2%m))) (Set.Iio (∑ j ∈ range (V+1), c j)) _
  generalize find c V 0 = f at F
  have pos : ∀ {x : Nat × Nat}, x.2 < c x.1 → 0 < cntCut w u g (V-x.1) := fun {x} hx =>
    Nat.pos_of_ne_zero fun h0 => by unfold c block at hx; rw [h0] at hx; simp at hx
  refine ⟨fun i hi => ?_, fun i hi j hj e => ?_, fun p hp => ?_⟩
  · obtain ⟨a,b⟩ := F.1 hi
    have d := pos (x := f i) b
    unfold c block at b
    have L := (left (f i).1).1 (Set.mem_Iio.2 ((Nat.div_lt_iff_lt_mul d).2 b))
    have R := (right (V-(f i).1)).1 (Set.mem_Iio.2 (Nat.mod_lt (f i).2 d))
    exact ⟨⟨L.1,L.2.1,rfl⟩,⟨R.1,R.2.1,rfl⟩,
      (congrArg₂ Nat.add L.2.2 R.2.2).trans (Nat.add_sub_of_le (Nat.le_of_lt_succ a))⟩
  · have b := (F.1 hi).2
    have b' := (F.1 hj).2
    have d := pos (x := f i) b
    have d' := pos (x := f j) b'
    unfold c block at b b'
    have h1 := Set.mem_Iio.2 ((Nat.div_lt_iff_lt_mul d).2 b)
    have h2 := Set.mem_Iio.2 ((Nat.div_lt_iff_lt_mul d').2 b')
    have r1 := Set.mem_Iio.2 (Nat.mod_lt (f i).2 d)
    have r2 := Set.mem_Iio.2 (Nat.mod_lt (f j).2 d')
    dsimp only at e
    obtain ⟨e1,e2⟩ := Prod.mk.inj e
    have e0 : (f i).1 = (f j).1 := by
      rw [← ((left _).1 h1).2.2, ← ((left _).1 h2).2.2, e1]
    rw [← e0] at e1 e2 h2 r2
    have ea := (left _).2.1 h1 h2 e1
    have eb := (right _).2.1 r1 r2 e2
    refine F.2.1 hi hj (Prod.ext e0 ?_)
    rw [← Nat.div_add_mod (f i).2 (cntCut w u g (V - (f i).1)), ea, eb, Nat.div_add_mod]
  · obtain ⟨hl,hr,hs⟩ := hp
    obtain ⟨i,hi,ei⟩ := (left p.1.sum).2.2 hl
    have e : V - p.1.sum = p.2.sum := by omega
    obtain ⟨j,hj,ej⟩ := (right (V-p.1.sum)).2.2 (by rw [e]; exact hr)
    rw [Set.mem_Iio] at hi hj
    have hr' : 0 < cntCut w u g (V-p.1.sum) := by omega
    let m := cntCut w u g (V-p.1.sum)
    have hlt : m * i + j < cntCut w t h p.1.sum * m := by
      calc _ < m * (i+1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hj _
           _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hi
    obtain ⟨r,h,e'⟩ := F.2.2 (show (p.1.sum,m*i+j) ∈ _ from ⟨by simp only; omega,hlt⟩)
    refine ⟨r,h,?_⟩
    simp only [e',m,Nat.mul_add_div hr',Nat.div_eq_of_lt hj,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hj,ei,ej]
end ShrincsGolfCandidate.S2769.Duplex
-- 2026-12-18, Kasimir. 2,753-byte HT0 right-half placement and counts.
namespace ShrincsGolfCandidate.S2769.HT0
open ShrincsGolfCandidate.S54F
open ShrincsGolfCandidate.S54F.Row.SelectorClip
open ShrincsGolfCandidate.S2795.Scheme.Counts (sum_getD)
open Duplex (Pair)
open Finset
def len (tail : Bool) := if tail then 9 else 10
def cuts (tail : Bool) := if tail then 1 else 2
def target (tail : Bool) := if tail then 395 else 448
def rightIdx (tail : Bool) (i : Nat) :=
  if tail then i + 11 else if i = 0 then 11 else if i = 1 then 20 else i + 10
def source (tail : Bool) (c : Nat) :=
  if tail then c - 11 else if c = 11 then 0 else if c = 20 then 1 else c - 10
def fixed (tail : Bool) (c : Nat) := tail && c == 20
def valid (tail : Bool) (p : Pair) :=
  Duplex.ok 54 11 11 (cuts tail) (len tail) (target tail) p
def zone (tail : Bool) := if tail then lastBlock else ordinary
def put (tail : Bool) (p : Pair) : r.Vec := fun i =>
  if i.val < 11 then p.1.getD i.val 0 else
    if fixed tail i.val then 53 else p.2.getD (source tail i.val) 0
def take (tail : Bool) (w : r.Vec) : Pair :=
  (List.ofFn (fun j : Fin 11 => r.vec w j.val),
    List.ofFn (fun j : Fin (len tail) => r.vec w (rightIdx tail j.val)))
theorem loc : ∀ t : Bool,
    (∀ i < 11, i < r.size ∧ r.width i = 53) ∧
    (∀ j < len t, 11 ≤ rightIdx t j ∧ rightIdx t j < r.size ∧
      fixed t (rightIdx t j) = false ∧ source t (rightIdx t j) = j ∧
      (if t then r.width (rightIdx t j) else short (rightIdx t j)) =
        54 - (if j < cuts t then 1 else 0)) ∧
    (∀ c < r.size, 11 ≤ c → fixed t c = false →
      source t c < len t ∧ rightIdx t (source t c) = c) := by decide +kernel
theorem left_take (t : Bool) (w : r.Vec) (i : Nat) (hi : i < 11) :
    (take t w).1.getD i 0 = r.vec w i := by
  rw [List.getD_eq_getElem _ _ (by simp [take,hi])]
  simp only [take,List.getElem_ofFn]
theorem right_take (t : Bool) (w : r.Vec) (j : Nat) (hj : j < len t) :
    (take t w).2.getD j 0 = r.vec w (rightIdx t j) := by
  rw [List.getD_eq_getElem _ _ (by simp [take,hj])]
  simp only [take,List.getElem_ofFn]
theorem left_put (t : Bool) (p : Pair) (i : Nat) (hi : i < 11) :
    r.vec (put t p) i = p.1.getD i 0 := by
  rw [Row.vec, dif_pos ((loc t).1 i hi).1]
  simp only [put,if_pos hi]
theorem right_put (t : Bool) (p : Pair) (j : Nat) (hj : j < len t) :
    r.vec (put t p) (rightIdx t j) = p.2.getD j 0 := by
  obtain ⟨hl,hr,hf,e,_⟩ := (loc t).2.1 j hj
  simp only [Row.vec,dif_pos hr,put,if_neg (Nat.not_lt.mpr hl),hf,Bool.false_eq_true,if_false,e]
theorem take_put (t : Bool) (p : Pair) (h : valid t p) : take t (put t p) = p := by
  obtain ⟨⟨hl,_,_⟩,⟨hr,_,_⟩,_⟩ := h
  apply Prod.ext
  · apply List.ext_getElem (by simp [take,hl])
    intro i hi hj
    rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hj,
      left_take _ _ _ (hj.trans_eq hl), left_put _ _ _ (hj.trans_eq hl)]
  · apply List.ext_getElem (by simp [take,hr])
    intro j hi hj
    rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hj,
      right_take _ _ _ (hj.trans_eq hr), right_put _ _ _ (hj.trans_eq hr)]
theorem last_iff (w : r.Vec) :
    w ∈ lastBlock ↔ w ∈ r.totalWords ∧ r.vec w 20 = 53 := by
  simp only [lastBlock,mem_sdiff,ordinary,Row.totalWords,mem_filter,Row.mem_box]
  refine and_congr_right fun hw => ?_
  have hi := hw.1
  constructor
  · intro hn
    have hh := hi 20 (by decide)
    change r.vec w 20 < 54 at hh
    by_contra he
    apply hn
    refine ⟨?_,hw.2⟩
    intro i h
    by_cases b : i = 20
    · subst i
      change r.vec w 20 < 53
      omega
    · simpa only [short, if_neg b] using hi i h
  · intro he h
    have hh := h.1 20 (by decide)
    change r.vec w 20 < 53 at hh
    omega
def bound (t : Bool) (i : Nat) := if t then r.width i else short i
theorem zone_iff (t : Bool) (w : r.Vec) :
    w ∈ zone t ↔ (∀ i < r.size, r.vec w i < bound t i) ∧ r.weight w = 448 ∧
      (t = true → r.vec w 20 = 53) := by
  cases t
  · rw [show zone false = ordinary by rfl,ordinary,mem_filter,Row.mem_box]
    simp only [Bool.false_eq_true, false_implies, and_true]
    try rfl
  · rw [show zone true = lastBlock by rfl,last_iff,Row.totalWords,mem_filter,Row.mem_box]
    simp only [and_assoc, true_implies]
    try rfl
theorem put_take (t : Bool) (w : r.Vec) (h : w ∈ zone t) : put t (take t w) = w := by
  funext i
  have hi := i.isLt
  have hw : r.vec w i.val = w i := dif_pos hi
  unfold put
  split_ifs with a b
  · exact (left_take _ _ _ a).trans hw
  · have hb : t = true ∧ i.val = 20 := by simpa [fixed] using b
    rw [← hw,hb.2,((zone_iff t w).mp h).2.2 hb.1]
  · have hb : fixed t i.val = false := Bool.eq_false_iff.mpr b
    obtain ⟨c,d⟩ := (loc t).2.2 _ hi (Nat.le_of_not_gt a) hb
    rw [right_take _ _ _ c,d,hw]
theorem weight_put (t : Bool) (p : Pair) (lh : p.1.length = 11) (rh : p.2.length = len t) :
    r.weight (put t p) = p.1.sum + p.2.sum + (if t then 53 else 0) := by
  rw [← sum_getD _ 11 lh, ← sum_getD _ (len t) rh]
  unfold Row.weight
  rw [show r.size = 21 from rfl]
  cases t
  · rw [show len false = 10 from rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    change 0 + p.1.getD 0 0 + p.1.getD 1 0 + p.1.getD 2 0 + p.1.getD 3 0 + p.1.getD 4 0 + p.1.getD 5 0 + p.1.getD 6 0 + p.1.getD 7 0 + p.1.getD 8 0 + p.1.getD 9 0 + p.1.getD 10 0 + p.2.getD 0 0 + p.2.getD 2 0 + p.2.getD 3 0 + p.2.getD 4 0 + p.2.getD 5 0 + p.2.getD 6 0 + p.2.getD 7 0 + p.2.getD 8 0 + p.2.getD 9 0 + p.2.getD 1 0 =
      0 + p.1.getD 0 0 + p.1.getD 1 0 + p.1.getD 2 0 + p.1.getD 3 0 + p.1.getD 4 0 + p.1.getD 5 0 + p.1.getD 6 0 + p.1.getD 7 0 + p.1.getD 8 0 + p.1.getD 9 0 + p.1.getD 10 0 + (0 + p.2.getD 0 0 + p.2.getD 1 0 + p.2.getD 2 0 + p.2.getD 3 0 + p.2.getD 4 0 + p.2.getD 5 0 + p.2.getD 6 0 + p.2.getD 7 0 + p.2.getD 8 0 + p.2.getD 9 0) + 0
    omega
  · rw [show len true = 9 from rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    change 0 + p.1.getD 0 0 + p.1.getD 1 0 + p.1.getD 2 0 + p.1.getD 3 0 + p.1.getD 4 0 + p.1.getD 5 0 + p.1.getD 6 0 + p.1.getD 7 0 + p.1.getD 8 0 + p.1.getD 9 0 + p.1.getD 10 0 + p.2.getD 0 0 + p.2.getD 1 0 + p.2.getD 2 0 + p.2.getD 3 0 + p.2.getD 4 0 + p.2.getD 5 0 + p.2.getD 6 0 + p.2.getD 7 0 + p.2.getD 8 0 + 53 =
      0 + p.1.getD 0 0 + p.1.getD 1 0 + p.1.getD 2 0 + p.1.getD 3 0 + p.1.getD 4 0 + p.1.getD 5 0 + p.1.getD 6 0 + p.1.getD 7 0 + p.1.getD 8 0 + p.1.getD 9 0 + p.1.getD 10 0 + (0 + p.2.getD 0 0 + p.2.getD 1 0 + p.2.getD 2 0 + p.2.getD 3 0 + p.2.getD 4 0 + p.2.getD 5 0 + p.2.getD 6 0 + p.2.getD 7 0 + p.2.getD 8 0) + 53
    omega
end ShrincsGolfCandidate.S2769.HT0
-- 2026-12-18, Kasimir. 2,753-byte HT0 split and rank count.
namespace ShrincsGolfCandidate.S2769.HT0
open ShrincsGolfCandidate.S54F
open ShrincsGolfCandidate.S54F.Row.SelectorClip
open Duplex (Pair)
open Finset
theorem left_bound : ∀ t : Bool, ∀ i < 11, bound t i = 53 := by decide +kernel
theorem put_ok (t : Bool) (p : Pair) (h : valid t p) : put t p ∈ zone t := by
  obtain ⟨⟨lh,hl,_⟩,⟨rh,hr,_⟩,hs⟩ := h
  refine (zone_iff _ _).mpr ⟨?_,?_,?_⟩
  · intro i hi
    by_cases h : i < 11
    · rw [left_put _ _ _ h,left_bound _ _ h]
      have a := hl i h
      rw [if_pos h] at a
      exact a
    by_cases hf : fixed t i = true
    · obtain ⟨ht,he⟩ : t = true ∧ i = 20 := by simpa [fixed] using hf
      subst i t
      exact show 53 < 54 by decide
    obtain ⟨a,b⟩ := (loc t).2.2 i hi (Nat.le_of_not_gt h) (Bool.eq_false_iff.mpr hf)
    have e : bound t (rightIdx t (source t i)) = _ :=
      ((loc t).2.1 _ a).2.2.2.2
    have d := right_put t p _ a
    rw [b] at e d
    rw [e,d]
    exact hr _ a
  · rw [weight_put _ _ lh rh, hs]
    cases t <;> decide
  · intro ht
    subst t
    rfl
theorem take_ok (t : Bool) (w : r.Vec) (hw : w ∈ zone t) : valid t (take t w) := by
  obtain ⟨hb,hs,_⟩ := (zone_iff _ _).mp hw
  have lh : (take t w).1.length = 11 := by simp [take]
  have rh : (take t w).2.length = len t := by simp [take]
  refine ⟨⟨lh,?_,rfl⟩,⟨rh,?_,rfl⟩,?_⟩
  · intro i hi
    have a := hb i ((loc t).1 _ hi).1
    rw [left_bound _ _ hi] at a
    rw [left_take _ _ _ hi,if_pos hi]
    exact a
  · intro j hj
    have h := (loc t).2.1 _ hj
    have e : bound t (rightIdx t j) = _ := h.2.2.2.2
    have a := hb _ h.2.1
    rw [e] at a
    rw [right_take _ _ _ hj]
    exact a
  · have eq := weight_put t (take t w) lh rh
    rw [put_take _ _ hw,hs] at eq
    unfold target
    split_ifs at * <;> omega
theorem assemble_bij (t : Bool) :
    Set.BijOn (put t) {p | valid t p} ↑(zone t) := by
  refine ⟨fun p hp => put_ok _ _ hp, fun p hp q hq h => ?_, fun w hw => ?_⟩
  · exact (take_put _ _ hp).symm.trans ((congrArg (take t) h).trans (take_put _ _ hq))
  · exact ⟨take t w,take_ok _ _ hw,put_take _ _ hw⟩
def num (t : Bool) := Duplex.count 54 11 11 (cuts t) (len t) (target t)
def word (t : Bool) (i : Nat) : r.Vec :=
  put t (Duplex.unrank 54 11 11 (cuts t) (len t) (target t) i)
theorem word_bij (t : Bool) : Set.BijOn (word t) (Set.Iio (num t)) ↑(zone t) :=
  (assemble_bij t).comp
    (Duplex.bij 54 11 11 (cuts t) (len t) (target t) le_rfl (by cases t <;> decide))
theorem num_eq (t : Bool) : num t = (zone t).card := by
  have he := word_bij t
  rw [← card_range (num t)]
  refine card_bij (fun i _ => word t i) (fun i hi => he.1 (mem_range.mp hi))
    (fun i hi j hj h => he.2.1 (mem_range.mp hi) (mem_range.mp hj) h) ?_
  intro w hw
  obtain ⟨i,hi,e⟩ := he.2.2 hw
  exact ⟨i,mem_range.mpr hi,e⟩
theorem num_prefix : num false = regular := (num_eq false).trans prefix_count
theorem num_tail : num true = raw - regular :=
  (num_eq true).trans (block_card.trans (by decide))
end ShrincsGolfCandidate.S2769.HT0
-- 2026-12-18, Kasimir. 2,753-byte HT0 concrete catalogue and two cuts.
namespace ShrincsGolfCandidate.S2769.HT0
open ShrincsGolfCandidate.S54F
open ShrincsGolfCandidate.S54F.Row.SelectorClip
open Finset
section
variable {A : Type} [DecidableEq A] {f g : Nat → A} {m n : Nat} {s t : Finset A}
def join (f g : Nat → A) (m i : Nat) := if i < m then f i else g (i-m)
theorem join_bij (hf : Set.BijOn f (Set.Iio m) ↑s)
    (hg : Set.BijOn g (Set.Iio (n-m)) ↑(t \ s)) (hs : s ⊆ t) (hm : m ≤ n) :
    Set.BijOn (join f g m) (Set.Iio n) ↑t := by
  have a {i} (h : i < m) : f i ∈ s := hf.1 h
  have b {i} (h : i < n) (k : ¬ i < m) : g (i-m) ∈ t ∧ g (i-m) ∉ s :=
    mem_sdiff.mp (hg.1 (show i-m < n-m by omega))
  refine ⟨fun i hi => ?_, fun i hi j hj e => ?_, fun w hw => ?_⟩
  · unfold join
    split_ifs with k
    · exact hs (a k)
    · exact (b hi k).1
  · change i < n at hi
    change j < n at hj
    unfold join at e
    split_ifs at e with ki kj kk
    · exact hf.2.1 ki kj e
    · exact False.elim ((b hj kj).2 (e ▸ a ki))
    · exact False.elim ((b hi ki).2 (e.symm ▸ a (i:=j) (by omega)))
    · have h : i-m = j-m := hg.2.1 (show i-m < n-m by omega) (show j-m < n-m by omega) e
      omega
  · by_cases h : w ∈ s
    · obtain ⟨i,hi,e⟩ := hf.2.2 h
      exact ⟨i,lt_of_lt_of_le hi hm,(if_pos hi).trans e⟩
    · obtain ⟨i,hi,e⟩ := hg.2.2 (mem_sdiff.mpr ⟨hw,h⟩)
      change i < n-m at hi
      refine ⟨m+i,show m+i < n by omega,?_⟩
      rw [join, if_neg (by omega), Nat.add_sub_cancel_left, e]
omit [DecidableEq A] in
theorem take_count {k : Nat} {good : Nat → Prop} [DecidablePred good]
    (hf : Set.BijOn f (Set.Iio n) ↑t) (hs : s ⊆ t)
    (hgood : ∀ i < n, good i ↔ f i ∈ s)
    (hpass : ∀ i < n, k ≤ i → good i) (hl : k ≤ m) (hm : m ≤ n) :
    ((range m).filter fun i => i < k ∧ good i).card = s.card - (n-k) := by
  let a := (range n).filter good
  let b := (range m).filter fun i => i < k ∧ good i
  have ha : a.card = s.card := by
    refine card_bij (fun i _ => f i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨x,y⟩ := mem_filter.mp hi
      exact (hgood _ (mem_range.mp x)).mp y
    · intro i hi j hj e
      exact hf.2.1 (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) e
    · intro w hw
      obtain ⟨i,hi,e⟩ := hf.2.2 (hs hw)
      exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi,(hgood i hi).mpr (e.symm ▸ hw)⟩,e⟩
  have hb : b ⊆ a := by
    intro i hi
    obtain ⟨x,y,z⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨range_mono hm x,z⟩
  have d : a \ b = range n \ range k := by
    ext i
    simp only [a,b,mem_sdiff,mem_filter,mem_range]
    constructor
    · rintro ⟨⟨hi,h⟩,hn⟩
      exact ⟨hi,fun hh => hn ⟨hh.trans_le hl,hh,h⟩⟩
    · rintro ⟨hi,h⟩
      exact ⟨⟨hi,hpass i hi (Nat.le_of_not_gt h)⟩,fun hh => h hh.2.1⟩
  have eq := congrArg Finset.card d
  have le := card_le_card hb
  rw [card_sdiff_of_subset hb,card_sdiff_of_subset (range_mono (hl.trans hm)),
    card_range,card_range] at eq
  change b.card = _
  omega
end
def vec := join (word false) (word true) regular
theorem vec_bij : Set.BijOn vec (Set.Iio raw) ↑r.totalWords := by
  have a := word_bij false
  have b := word_bij true
  rw [num_prefix] at a
  rw [num_tail] at b
  exact join_bij (f := word false) (g := word true) (m:=regular)
    a b prefix_sub (by decide)
def meets (row : Row) (f : Nat → row.Vec) (i : Nat) :=
  row.Covers (row.vec (f i))
instance (row : Row) (f : Nat → row.Vec) (i : Nat) : Decidable (meets row f i) := by
  unfold meets Row.Covers
  infer_instance
abbrev covered := meets r vec
theorem all_valid (row : Row) (f : Nat → row.Vec) (n : Nat)
    (h : Set.BijOn f (Set.Iio n) ↑row.totalWords) (i : Nat) (hi : i < n) :
    row.Valid (row.vec (f i)) := (row.mem_total _).mp (h.1 hi)
private theorem clips (row : Row) (f g : Nat → row.Vec) (m n k q : Nat) (s : Finset row.Vec)
    (hb : Set.BijOn (join f g m) (Set.Iio n) ↑row.totalWords)
    (ht : Set.BijOn g (Set.Iio (n-m)) ↑s)
    (hp : s ⊆ row.goodWords) (hs : row.goodWords ⊆ row.totalWords)
    (hm : m ≤ k) (hk : k ≤ q) (hq : q ≤ n) :
    ((range q).filter fun i => i < k ∧ meets row (join f g m) i).card =
      row.goodWords.card - (n-k) := by
  have he (i : Nat) (hi : i < n) :
      meets row (join f g m) i ↔ join f g m i ∈ row.goodWords := by
    rw [Row.mem_good]
    exact ⟨fun h => ⟨all_valid row _ n hb i hi,h⟩,fun h => h.2⟩
  refine take_count hb hs he ?_ hk hq
  intro i hi h
  apply (he i hi).mpr
  rw [join, if_neg (by omega)]
  exact hp (ht.1 (show i-m < n-m by omega))
theorem count_skip :
    ((range (N_HTX 0)).filter fun i => i < goodLimit ∧ covered i).card = N_SKIP 0 := by
  have he := word_bij true
  rw [num_tail] at he
  refine (clips r (word false) (word true) regular raw goodLimit (N_HTX 0) lastBlock
    vec_bij he block_passes good_subset thresholds.1 thresholds.2.1 thresholds.2.2.1).trans ?_
  rw [pass_count]
  exact thresholds.2.2.2.1
end ShrincsGolfCandidate.S2769.HT0
-- 2026-12-18, Kasimir. 2,753-byte HT0 executable rank and carry gate.
namespace ShrincsGolfCandidate.S2769.HT0
open ShrincsGolfCandidate.S54F
open ShrincsGolfCandidate.S54F.Row.SelectorClip
open ShrincsGolfCandidate.S2795.Budgets.SignV (card_low_carry)
open Finset
def digits (i : Nat) := List.ofFn (vec i)
def pass (i : Nat) := i < goodLimit ∧ covered i
instance (i : Nat) : Decidable (pass i) := by unfold pass; infer_instance
def rank (a : BitVec 256) := hWotsX a % N_HTX 0
def carry (a : BitVec 256) := hWotsX a / N_HTX 0 % htCarryT 0
def inRange (a : BitVec 256) := hWotsX a < K_HIT_144 * htCarryT 0 * N_HTX 0
instance (a : BitVec 256) : Decidable (inRange a) := by unfold inRange; infer_instance
def check (a : BitVec 256) : Option (List Nat × Nat) :=
  if inRange a then some (digits (rank a),carry a) else none
def offer (t : Nat) (a : BitVec 256) : Option (List Nat × Bool) :=
  if inRange a ∧ carry a = t then some (digits (rank a),decide (pass (rank a))) else none
theorem rank_valid (i : Nat) (hi : i < N_HTX 0) : r.Valid (r.vec (vec i)) :=
  all_valid r vec raw vec_bij i (hi.trans_le thresholds.2.2.1)
theorem inj {i j : Nat} (hi : i < N_HTX 0) (hj : j < N_HTX 0) (e : digits i = digits j) :
    i = j :=
  vec_bij.2.1 (hi.trans_le thresholds.2.2.1) (hj.trans_le thresholds.2.2.1) (List.ofFn_injective e)
private theorem as_list (R : Row) (w : R.Vec) :
    (fun j => (List.ofFn w).getD j 0) = R.vec w := by
  funext j
  by_cases h : j < R.size
  · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using h),
        List.getElem_ofFn,Row.vec,dif_pos h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none
      (show (List.ofFn w).length ≤ j by simpa using Nat.le_of_not_gt h),Row.vec,h]
theorem check_ok (a : BitVec 256) (ds : List Nat) (t : Nat)
    (h : check a = some (ds,t)) :
    ds.length = 21 ∧ r.Valid (fun j => ds.getD j 0) ∧ ds.sum = 448 ∧ t < htCarryT 0 := by
  unfold check at h
  split_ifs at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have ha := rank_valid (rank a) (Nat.mod_lt _ (by decide))
  refine ⟨List.length_ofFn,?_,?_,Nat.mod_lt _ (by decide)⟩
  · unfold digits
    rw [as_list]
    exact ha
  · unfold digits
    rw [← ShrincsGolfCandidate.S2795.Scheme.Counts.sum_getD _ r.size List.length_ofFn]
    exact (congrArg (fun d : Nat → Nat => ∑ j ∈ range r.size, d j)
      (as_list r (vec (rank a)))).trans ha.2
theorem offer_ok (a : BitVec 256) (ds : List Nat) (t : Nat) (b : Bool)
    (h : offer t a = some (ds,b)) :
    check a = some (ds,t) ∧ (b = true ↔ rank a < goodLimit ∧ r.Covers (fun j => ds.getD j 0)) := by
  unfold offer at h
  split_ifs at h with hc
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rw [check, if_pos hc.1, hc.2, decide_eq_true_eq]
  unfold digits
  rw [as_list]
  exact ⟨rfl,Iff.rfl⟩
theorem accept_iff (a : BitVec 256) (t : Nat) :
    (offer t a).map Prod.snd = some true ↔ inRange a ∧ carry a = t ∧ pass (rank a) := by
  unfold offer
  split_ifs with h
  · simp only [Option.map_some,Option.some.injEq,decide_eq_true_eq,h.1,h.2,true_and]
  · simp only [Option.map_none,reduceCtorEq,false_iff]
    exact fun e => h ⟨e.1,e.2.1⟩
theorem count_accept (t : Nat) (ht : t < htCarryT 0) :
    (univ.filter fun a => (offer t a).map Prod.snd = some true).card =
      K_HIT_144 * N_SKIP 0 * 2^112 := by
  have he : ((range (N_HTX 0)).filter pass).card = N_SKIP 0 := count_skip
  rw [← he, ← card_low_carry (Bud.carry_room 0 (by decide)) ht pass]
  exact congrArg Finset.card (filter_congr (fun a _ => accept_iff a t))
theorem count_offered (t : Nat) (ht : t < htCarryT 0) :
    (univ.filter fun a => (offer t a).isSome).card =
      K_HIT_144 * N_HTX 0 * 2^112 := by
  have he := card_low_carry (Bud.carry_room 0 (by decide)) ht (fun _ => True)
  rw [filter_true,card_range] at he
  refine Eq.trans ?_ he
  apply congrArg Finset.card
  refine filter_congr fun a _ => ?_
  change (offer t a).isSome = true ↔ inRange a ∧ carry a = t ∧ True
  unfold offer
  split_ifs with h
  · simp [h.1,h.2]
  · simp [h]
end ShrincsGolfCandidate.S2769.HT0
-- 2026-12-18, Kasimir. 2,753-byte few-time offer and HT0 acceptance.
-- Adapted from SkelScheme.ftsOfferM and SkelCorrect.offer_good at
-- 95b69c39d6fd (PiHiker from matejbester #974). The clipped rank guard
namespace ShrincsGolfCandidate.S2769.PairedVerify
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S54F.Row.SelectorClip (r)
def choose0 (t : Nat) : Judge where
  ok a := (HT0.offer t a).any Prod.snd
  bad a := (HT0.offer t a).any fun x => !x.2
def payload (t : Nat) (a : BitVec 256) : List Nat :=
  ((HT0.offer t a).map Prod.fst).getD []
def carried (a : BitVec 256) (t : Nat) (ds : List Nat) : Prop :=
  HT0.check a = some (ds,t) ∧ r.Covers (fun i => ds.getD i 0)
theorem check0 {t : Nat} {a : BitVec 256} (h : (choose0 t).ok a = true) :
    carried a t (payload t a) := by
  change (HT0.offer t a).any Prod.snd = true at h
  unfold payload
  rcases he : HT0.offer t a with _|⟨ds,b⟩ <;> rw [he] at h
  · cases h
  · change b = true at h
    obtain ⟨hc,hs⟩ := HT0.offer_ok _ _ _ _ he
    exact ⟨hc,(hs.mp h).2⟩
theorem skip0 (t : Nat) (a : BitVec 256) :
    (choose0 t).bad a = true ↔
      HT0.inRange a ∧ HT0.carry a = t ∧ ¬HT0.pass (HT0.rank a) := by
  change (HT0.offer t a).any (fun x => !x.2) = true ↔ _
  unfold HT0.offer
  split_ifs with h
  · simp [h.1,h.2]
  · change false = true ↔ _
    simp only [Bool.false_eq_true,false_iff]
    exact fun e => h ⟨e.1,e.2.1⟩
def tryFts (seed : BitVec 128) (gd : Item) (sib : Node) :
    OracleComp HashSpec (Option (FtsOut × List Nat)) := do
  let (tops, g, eds) ← signRounds seed gd ROUNDS []
  let cr := (auth0Strip 0 sib).2
  let k := gd.pos.uLog + 3
  let ctx := ftsCtx gd.pos.nat tops (digits books gd 0)
  let t ← fullU (upCtx ctx k 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0))
    (choose0 cr) (ftsShape gd.pos.uLog) k
  match t with
  | none => pure none
  | some q => do
      let a ← hQuery (wireHWots 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) 0 q.1.val q.2.val)
      pure (some (openFts (old gd) q g eds,payload cr a))
attribute [local irreducible] wireHWots evalWithAnswerFn fullU payload choose0
def parentAsk (p : HTPos) (x : Node × Node) :=
  wireHWots 0 (htTree 0 p.nat) (p.leafAt 0) 0 x.1 x.2
theorem offer_good (h : Hash) (c : Ctx) (t : Tr) (k : Nat) (hk : 0 < k)
    (p : HTPos) (cr : Nat) (q : VT × VT)
    (e : evalWithAnswerFn h (fullU (upCtx c k 0 (htTree 0 p.nat) (p.leafAt 0))
      (choose0 cr) t k) = some q) :
    PairGood h c t k q ∧
    carried (h (parentAsk p (nodesOf q))) cr (payload cr (h (parentAsk p (nodesOf q)))) := by
  obtain ⟨g,a⟩ := Signer.fullU_good h _ _ _ _ _ e
  refine ⟨Signer.pair_congr h (c' := c) (c := upCtx c k 0 (htTree 0 p.nat) (p.leafAt 0))
    rfl rfl hk (fun j hj => by funext i n x y; exact if_neg hj.ne) g,?_⟩
  rw [show (upCtx c k 0 (htTree 0 p.nat) (p.leafAt 0)).ask k 0 0 q.1.val q.2.val =
    wireHWots 0 (htTree 0 p.nat) (p.leafAt 0) 0 q.1.val q.2.val from if_pos rfl] at a
  exact check0 a
theorem tryFts_made (h : Hash) (seed : BitVec 128) (gd : Item) (sib : Node)
    {f : FtsOut} {d0 : List Nat}
    (e : evalWithAnswerFn h (tryFts seed gd sib) = some (f,d0)) :
    (∃ q, FMade h seed gd f q) ∧
    carried (h (parentAsk gd.pos f.top)) (auth0Strip 0 sib).2 d0 := by
  rw [tryFts,evalWithAnswerFn_bind] at e
  dsimp only at e
  rw [evalWithAnswerFn_bind] at e
  generalize hq : evalWithAnswerFn h (fullU _ _ _ _) = s at e
  rcases s with _ | q
  · rw [evalWithAnswerFn_pure] at e; cases e
  obtain ⟨g, hw⟩ := offer_good h _ _ (gd.pos.uLog+3) (by omega) gd.pos _ q hq
  dsimp only at e
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_pure] at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
  have hm : FMade h seed gd (openFts (old gd) q (evalWithAnswerFn h (signRounds seed gd ROUNDS [])).2.1
    (evalWithAnswerFn h (signRounds seed gd ROUNDS [])).2.2) q := ⟨g,rfl⟩
  refine ⟨⟨q,hm⟩,?_⟩
  rw [hm.top]
  exact hw
end ShrincsGolfCandidate.S2769.PairedVerify
-- 2026-12-18, Kasimir. Static count data for the two clipped HT0 blocks.
-- Uses WotsDpTab and WotsDpRows from Sikloon-btc PR 1008, 95b69c39d6fd
-- (PiHiker from matejbester PR 974). Cell splitting adapted from cell_parts.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Survive
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
def cells (p k n : Nat) : List Nat :=
  let a := (dpRows (widths 54 p k)).getLastD []
  (List.range n).map fun x => a.getD (if x < 444 then x else dpDegree 54 p k - x) 0
theorem cells_length (p k n : Nat) : (cells p k n).length = n := by simp [cells]
theorem cells_value {p k n x : Nat} (hx : x < (cells p k n).length)
    (hn : n ≤ 444 ∨ n ≤ dpDegree 54 p k + 1) (hk : k ≤ 11) :
    (cells p k n)[x] = count 54 p k x := by
  have H := last_row (w := 54) (by decide) p k
  have hx' : x < n := by rwa [cells_length] at hx
  have hd : dpDegree 54 p k ≤ 583 := by unfold dpDegree; omega
  dsimp only [cells] at hx ⊢
  rw [List.getElem_map, List.getElem_range]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by rw [H.1]; omega)]
    exact H.2 _ _
  · rw [List.getD_eq_getElem _ _ (by rw [H.1]; omega), H.2]
    exact (count_reflect (w := 54) (by decide) p k x (by omega)).symm
abbrev Spec := Nat × Nat × Nat
def spec : List Spec :=
  [(0,0,1),(0,1,27),(0,2,53),(0,3,79),(0,4,105),(0,5,131),
   (0,6,157),(0,7,183),(0,8,209),(0,9,235),(0,10,439),(0,11,449),
   (8,0,1),(8,1,27),(8,2,54),(8,3,80),(8,4,107),(8,5,133),
   (8,6,160),(8,7,186),(8,8,213),(8,9,396),(8,9,239),(8,10,449)]
def chunk (a : Spec) := wordsLE (cells a.1 a.2.1 a.2.2)
def size (xs : List Spec) := (xs.map (fun x => x.2.2)).sum
def block := spec.flatMap chunk
def base : Nat := 0xfea4e0
def offset (i : Nat) := size (spec.take i)
theorem chunk_len (xs : List Spec) : (xs.flatMap chunk).length = 8 * size xs := by
  induction xs with
  | nil => simp [size]
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, chunk, wordsLE_length, cells_length]
    unfold size
    rw [List.map_cons, List.sum_cons, Nat.mul_add, Nat.mul_comm x.2.2]
theorem block_len : block.length = 32904 := by rw [block, chunk_len]; decide +kernel
theorem split_cell {xs : List Spec} {i p k n x : Nat}
    (hi : i < xs.length) (he : xs[i] = (p,k,n)) (hx : x < n)
    (hn : n ≤ 444 ∨ n ≤ dpDegree 54 p k + 1) (hk : k ≤ 11) :
    ∃ pre post, xs.flatMap chunk =
      pre ++ (bytesLE (count 54 p k x) 8 ++ post) ∧
      pre.length = 8 * (size (xs.take i) + x) := by
  let a := cells p k n
  have h : x < a.length := by rwa [show a.length = n from cells_length ..]
  have v : a[x] = count 54 p k x := cells_value h hn hk
  have e : wordsLE a = wordsLE (a.take x) ++
      (bytesLE (count 54 p k x) 8 ++ wordsLE (a.drop (x+1))) := by
    conv_lhs => rw [← List.take_append_drop x a, List.drop_eq_getElem_cons h, v]
    rw [wordsLE, List.flatMap_append, List.flatMap_cons]
    rfl
  refine ⟨(xs.take i).flatMap chunk ++ wordsLE (a.take x),
    wordsLE (a.drop (x+1)) ++ (xs.drop (i+1)).flatMap chunk, ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons hi, he]
    rw [List.flatMap_append, List.flatMap_cons, show chunk (p,k,n) = wordsLE a from rfl, e]
    simp only [List.append_assoc]
  · rw [List.length_append, chunk_len, wordsLE_length, List.length_take,
      min_eq_left h.le, Nat.mul_add, Nat.mul_comm x]
inductive Side where
  | left
  | regular
  | tail
  deriving DecidableEq
open Side
def plain (a : Side) := if a = left then 0 else 8
def len (a : Side) := match a with | left => 11 | regular => 10 | tail => 9
def total (a : Side) := if a = tail then 395 else 448
def index (a : Side) (k : Nat) :=
  if a = left then k else if a = regular ∧ 9 ≤ k then k+13 else k+12
def span (a : Side) (k : Nat) := (spec.getD (index a k) (0,0,0)).2.2
def start (a : Side) (k : Nat) := base + 8 * offset (index a k)
def addr (a : Side) (k x : Nat) := start a k + 8*x
def slide (a : Side) (k : Nat) := if a = regular ∧ k = 9 then 3168 else 0
def cursor (a : Side) (k x : Nat) := addr a k x - slide a k
theorem layout (a : Side) : ∀ k ≤ len a,
    index a k < spec.length ∧
    spec.getD (index a k) (0,0,0) = (plain a,k,span a k) ∧
    (span a k ≤ 444 ∨ span a k ≤ dpDegree 54 (plain a) k + 1) ∧
    (if k = len a then total a else dpDegree 54 (plain a) k / 2) < span a k ∧
    0x10000 ≤ start a k ∧ start a k + 8 * 531 ≤ 2^24 ∧ start a k % 8 = 0 ∧
    k ≤ 11 := by cases a <;> decide +kernel
def Table (s : MachineState) (a : Side) : Prop :=
  ∀ k ≤ len a, ∀ x ≤ total a, k = len a ∨ 2*x ≤ dpDegree 54 (plain a) k →
    s.getMem (BitVec.ofNat 64 (addr a k x)) = BitVec.ofNat 64 (count 54 (plain a) k x)
theorem table_of_bytes {s : MachineState} (h : DataAt block base s) (a : Side) :
    Table s a := by
  intro k hk x hx live
  obtain ⟨hi,he,hn,hs,_,_,_,hk'⟩ := layout a k hk
  rw [List.getD_eq_getElem _ _ hi] at he
  have hx' : x < span a k := by split_ifs at hs <;> omega
  obtain ⟨pre,post,e,hp⟩ := split_cell hi he hx' hn hk'
  unfold block at h
  rw [e] at h
  have hb : (bytesLE (count 54 (plain a) k x) 8).length = 8 := by simp [bytesLE]
  have m := h (offset (index a k) + x) (by
    unfold offset; rw [List.length_append,List.length_append,hb]; omega)
  have ht := List.take_left (l₁ := bytesLE (count 54 (plain a) k x) 8) (l₂ := post)
  rw [hb] at ht
  change pre.length = 8 * (offset (index a k) + x) at hp
  rw [← hp, List.drop_left, ht, read_word] at m
  rw [addr, start, Nat.add_assoc, ← Nat.mul_add, ← hp]
  exact m
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- Adapted 2026-12-18 by Kasimir from WotsDpHalf in PR 1008, 95b69c39d6fd.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
private def uhA : List (BitVec 32) := (Survive.halfCode.drop 0).take 17
private def uhZ : List (BitVec 32) := (Survive.halfCode.drop 17).take 1
private def uhSkip : List (BitVec 32) := (Survive.halfCode.drop 18).take 2
private def uhM : List (BitVec 32) := (Survive.halfCode.drop 20).take 2
private def uhV : List (BitVec 32) := (Survive.halfCode.drop 22).take 2
private def uhC : List (BitVec 32) := (Survive.halfCode.drop 24).take 3
private def uhB : List (BitVec 32) := (Survive.halfCode.drop 27).take 2
private def uhE : List (BitVec 32) := (Survive.halfCode.drop 29).take 3
private def uhD : List (BitVec 32) := (Survive.halfCode.drop 32).take 9
shrincs_block uhAs := symRun {} uhA 0x1000#64 30
shrincs_block uhZs := symRun {} uhZ 0x1000#64 30
shrincs_block uhSkips := symRun {} uhSkip 0x1000#64 30
shrincs_block uhMs := symRun {} uhM 0x1000#64 30
shrincs_block uhVs := symRun {} uhV 0x1000#64 30
shrincs_block uhCs := symRun {} uhC 0x1000#64 30
shrincs_block uhBs := symRun {} uhB 0x1000#64 30
shrincs_block uhEs := symRun {} uhE 0x1000#64 30
shrincs_block uhDs := symRun {} uhD 0x1000#64 30
private theorem uhAi : allPcIndep uhA = true := rfl
private theorem uhZi : allPcIndep uhZ = true := rfl
private theorem uhSkipi : allPcIndep uhSkip = true := rfl
private theorem uhMi : allPcIndep uhM = true := rfl
private theorem uhVi : allPcIndep uhV = true := rfl
private theorem uhCi : allPcIndep uhC = true := rfl
private theorem uhBi : allPcIndep uhB = true := rfl
private theorem uhEi : allPcIndep uhE = true := rfl
private theorem uhDi : allPcIndep uhD = true := rfl
private def rowD (a w c : Word) : Word :=
  (a + 18446744073709551615#64) * w - (if (0#64).ult c then 1 else 0)
private def rowBytes (d : Word) : Word :=
  (((d >>> 1) + 1#64) <<< 3) + 1424#64 * (d >>> 9)
section
variable {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCode) (s : MachineState)
include hc
private theorem uhA_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Steps image s 17 23 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
    t.getReg .x11 = s.getReg .x11 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30)) ∧
    t.getReg .x28 = s.getReg .x11 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30)) ∧
    t.getReg .x16 = (s.getReg .x16 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30))) ∧
    t.getReg .x12 = ((s.getReg .x16 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30))) + ((rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30)) <<< 3)) ∧
    t.getReg .x15 = ((s.getReg .x16 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30))) + ((rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30)) <<< 3)) + (s.getReg .x16 - rowBytes (rowD (s.getReg .x14) (s.getReg .x31) (s.getReg .x30))) ∧
    RegsPreserved [.x5, .x6, .x7, .x11, .x12, .x15, .x16, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhAs uhAi (CodeAt.sub hc 0 17 (by decide)) s hpc
    (by simp [Result.obligs, uhAs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhAs.res, E.eval]),
    rfl, rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhZ_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 17)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = (if (!((s.getReg .x12).ult (s.getReg .x11))) = true then
      b + BitVec.ofNat 64 (4 * 20) else b + BitVec.ofNat 64 (4 * 18)) ∧
    RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhZs uhZi (CodeAt.sub hc 17 1 (by decide)) s hpc
    (by simp [Result.obligs, uhZs.res, Oblig.all])
  exact ⟨_, h, br_pc (x := 4108#64) (y := 4100#64) rfl (by decide) (by decide),
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhSkip_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 18)) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
    t.getReg .x11 = s.getReg .x11 - 8#64 ∧
    RegsPreserved [.x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhSkips uhSkipi (CodeAt.sub hc 18 2 (by decide)) s hpc
    (by simp [Result.obligs, uhSkips.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhSkips.res, E.eval]),
    sub_imm _ _ 18446744073709551608#64 (by decide), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhM_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 20)) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if (!((s.getReg .x15 - s.getReg .x11).ult (s.getReg .x11))) = true then
      b + BitVec.ofNat 64 (4 * 27) else b + BitVec.ofNat 64 (4 * 22)) ∧
    t.getReg .x5 = s.getReg .x15 - s.getReg .x11 ∧
    RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhMs uhMi (CodeAt.sub hc 20 2 (by decide)) s hpc
    (by simp [Result.obligs, uhMs.res, Oblig.all])
  exact ⟨_, h, br_pc (x := 4124#64) (y := 4104#64) rfl (by decide) (by decide),
    rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhV_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 22)) (hv : accessValid (s.getReg .x5) 8 = true) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if (s.getReg .x10).ult (s.getMem (s.getReg .x5)) = true then
      b + BitVec.ofNat 64 (4 * 32) else b + BitVec.ofNat 64 (4 * 24)) ∧
    t.getReg .x5 = s.getMem (s.getReg .x5) ∧
    RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhVs uhVi (CodeAt.sub hc 22 2 (by decide)) s hpc
    (by simpa [Result.obligs, uhVs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
  exact ⟨_, h, br_pc (x := 4136#64) (y := 4104#64) rfl (by decide) (by decide),
    rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhC_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 24)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 20) ∧
    t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧
    t.getReg .x11 = s.getReg .x11 - 8#64 ∧
    RegsPreserved [.x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhCs uhCi (CodeAt.sub hc 24 3 (by decide)) s hpc
    (by simp [Result.obligs, uhCs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhCs.res, E.eval]),
    rfl, sub_imm _ _ 18446744073709551608#64 (by decide), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhB_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 27)) (hv : accessValid (s.getReg .x11) 8 = true) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = (if (s.getReg .x10).ult (s.getMem (s.getReg .x11)) = true then
      b + BitVec.ofNat 64 (4 * 32) else b + BitVec.ofNat 64 (4 * 29)) ∧
    t.getReg .x5 = s.getMem (s.getReg .x11) ∧
    RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhBs uhBi (CodeAt.sub hc 27 2 (by decide)) s hpc
    (by simpa [Result.obligs, uhBs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
  exact ⟨_, h, br_pc (x := 4116#64) (y := 4104#64) rfl (by decide) (by decide),
    rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhE_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 29)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 20) ∧
    t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧
    t.getReg .x11 = s.getReg .x11 - 8#64 ∧
    RegsPreserved [.x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhEs uhEi (CodeAt.sub hc 29 3 (by decide)) s hpc
    (by simp [Result.obligs, uhEs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhEs.res, E.eval]),
    rfl, sub_imm _ _ 18446744073709551608#64 (by decide), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
private theorem uhD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 32)) (hv : accessValid (s.getReg .x13) 8 = true) : ∃ t, Steps image s 9 9 t ∧
    t.pc = (if (s.getReg .x14 - 1#64 != 0#64) = true then b + BitVec.ofNat 64 (4 * 0) else b + BitVec.ofNat 64 (4 * 41)) ∧
    t.getReg .x13 = s.getReg .x13 + 8#64 ∧ t.getReg .x14 = s.getReg .x14 - 1#64 ∧
    t.getReg .x11 = s.getReg .x11 - s.getReg .x30 ∧ t.getReg .x16 = s.getReg .x16 - s.getReg .x30 ∧ t.getReg .x30 = 0#64 ∧
    RegsPreserved [.x6, .x11, .x13, .x14, .x16, .x30] s t ∧
    ∀ a, t.getMem a = if a = s.getReg .x13 then (s.getReg .x28 - s.getReg .x11) >>> 3 else s.getMem a := by
  have h := symRun_reloc uhDs uhDi (CodeAt.sub hc 32 9 (by decide)) s hpc
    (by simpa [Result.obligs, uhDs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, ?_, rfl, rfl, rfl, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · exact br_pc (x := 3968#64) (y := 4132#64) (congrArg (· != 0#64) (sub_imm (s.getReg .x14) 1#64 18446744073709551615#64 (by decide))) (by decide) (by decide)
  · exact sub_imm _ _ 18446744073709551615#64 (by decide)
  · simp only [SymState.toState_getMem, uhDs.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    rfl
end
open Survive (dpDegree dpSpan dpStart)
def mult (lane : Side) := if lane = Side.left then 52 else 53
theorem limits (lane : Side) (k : Nat) (hk : k ≤ len lane) :
    0x10000 ≤ start lane k ∧ start lane k + 8 * 531 ≤ 2^24 ∧
    start lane k % 8 = 0 ∧ total lane ≤ 448 ∧ len lane ≤ 11 := by
  obtain ⟨_,_,_,_,a,b,c,_⟩ := layout lane k hk
  exact ⟨a,b,c,by cases lane <;> decide,by cases lane <;> decide⟩
private theorem row_arith (lane : Side) : ∀ k < len lane,
    let d := rowD (BitVec.ofNat 64 (k+1)) (BitVec.ofNat 64 (mult lane))
      (BitVec.ofNat 64 (slide lane k))
    rowBytes d = BitVec.ofNat 64 (8 * span lane k) ∧
    (d <<< 3) = BitVec.ofNat 64 (8 * dpDegree 54 (plain lane) k) ∧
    cursor lane (k+1) 0 = addr lane k 0 + 8 * span lane k := by
  cases lane <;> decide +kernel
theorem slide_le (lane : Side) (k : Nat) : slide lane k ≤ 3168 := by
  unfold slide
  split <;> decide
theorem step (lane : Side) (k x : Nat) (hk : k ≤ len lane) :
    addr lane k x = cursor lane k x + slide lane k := by
  have := (limits lane k hk).1
  have := slide_le lane k
  unfold cursor addr
  omega
private theorem addr_prev {lane : Side} {k : Nat} (hk : k < len lane) (x : Nat) :
    BitVec.ofNat 64 (cursor lane (k+1) x) - BitVec.ofNat 64 (8 * span lane k) =
      BitVec.ofNat 64 (addr lane k x) := by
  have h := (row_arith lane k hk).2.2
  have := (limits lane (k+1) hk).1
  have := slide_le lane (k+1)
  rw [show cursor lane (k+1) x = addr lane k x + 8 * span lane k by
      unfold cursor addr at h ⊢; omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
private theorem degree_le (lane : Side) {k : Nat} (hk : k ≤ 10) :
    dpDegree 54 (plain lane) k ≤ 530 := by unfold dpDegree; omega
private theorem ent_add (lane : Side) (k x : Nat) :
    addr lane k 0 + 8*x = addr lane k x := by unfold addr; omega
private theorem col_prev {lane : Side} {k sm d : Nat} (h : d+1 ≤ sm)
    (hb : addr lane k (sm-d) < 2^64) :
    BitVec.ofNat 64 (addr lane k (sm-d)) - 8#64 =
      BitVec.ofNat 64 (addr lane k (sm-(d+1))) := by
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by unfold addr; omega) hb]
  congr 1
  unfold addr; omega
private theorem read_column {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCode)
    {lane : Side} {k x : Nat} (hk : k ≤ 10)
    (hkn : k < len lane) (hx : x ≤ total lane) (hd : x ≤ dpDegree 54 (plain lane) k)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4*20))
    (tblAt : Table s lane)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (addr lane k x))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (addr lane k (dpDegree 54 (plain lane) k)
      + addr lane k 0)) :
    ∃ t, Steps image s 4 4 t ∧
      (if (s.getReg .x10).ult (BitVec.ofNat 64 (count 54 (plain lane) k x)) = true then
        t.pc = b + BitVec.ofNat 64 (4*32)
       else t.pc = b + BitVec.ofNat 64 (4*24) ∨ t.pc = b + BitVec.ofNat 64 (4*29)) ∧
      t.getReg .x5 = BitVec.ofNat 64 (count 54 (plain lane) k x) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let D := dpDegree 54 (plain lane) k
  let a := addr lane k
  obtain ⟨hl, hb, ha, hV, _⟩ := limits lane k hkn.le
  have hD : D ≤ 530 := degree_le lane hk
  change x ≤ D at hd
  change s.getReg .x11 = BitVec.ofNat 64 (a x) at h11
  change s.getReg .x15 = BitVec.ofNat 64 (a D + a 0) at h15
  have valid (j : Nat) (hj : j ≤ total lane) : accessValid (BitVec.ofNat 64 (a j)) 8 = true := by
    unfold a addr
    exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)
  have flip : s.getReg .x15 - s.getReg .x11 = BitVec.ofNat 64 (a (D-x)) := by
    rw [h15,h11,bv_ofNat_sub (by unfold a addr; omega) (by unfold a addr; omega)]
    congr 1
    unfold a addr; omega
  obtain ⟨u, su, pu, u5, ru, mu⟩ := uhM_run hc s hpc
  rw [flip] at u5
  rw [flip,h11,ofNat_ult (by unfold a addr; omega) (by unfold a addr; omega)] at pu
  by_cases lo : 2*x ≤ D
  · have e : ¬a (D-x) < a x := by unfold a addr; omega
    rw [decide_eq_false e] at pu
    obtain ⟨t, st, pt, t5, rt, mt⟩ := uhB_run hc u (by simpa using pu)
      (by rw [ru .x11 (by decide), h11]; exact valid _ hx)
    have load : u.getMem (u.getReg .x11) = BitVec.ofNat 64 (count 54 (plain lane) k x) := by
      rw [mu, ru .x11 (by decide), h11]
      exact tblAt k hkn.le x hx (.inr lo)
    rw [load, ru .x10 (by decide)] at pt
    rw [load] at t5
    refine ⟨t, su.trans st, ?_, t5, ru.trans rt (by decide) (by decide),
      fun z => (mt z).trans (mu z)⟩
    split_ifs at pt ⊢
    · exact pt
    · exact Or.inr pt
  · have e : a (D-x) < a x := by unfold a addr; omega
    rw [decide_eq_true e] at pu
    obtain ⟨t, st, pt, t5, rt, mt⟩ := uhV_run hc u (by simpa using pu)
      (by rw [u5]; exact valid _ (by omega))
    have load : u.getMem (u.getReg .x5) = BitVec.ofNat 64 (count 54 (plain lane) k x) := by
      rw [mu, u5, count_reflect (w := 54) (by decide) (plain lane) k x hd]
      exact tblAt k hkn.le (D-x) (by omega) (.inr (by change 2*(D-x) ≤ D; omega))
    rw [load, ru .x10 (by decide)] at pt
    rw [load] at t5
    refine ⟨t, su.trans st, ?_, t5, ru.trans rt (by decide) (by decide),
      fun z => (mt z).trans (mu z)⟩
    split_ifs at pt ⊢
    · exact pt
    · exact Or.inl pt
private theorem failed_column {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCode)
    (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4*24) ∨ s.pc = b + BitVec.ofNat 64 (4*29)) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4*20) ∧
      t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧ t.getReg .x11 = s.getReg .x11 - 8#64 ∧
      RegsPreserved [.x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  exact hpc.elim (uhC_run hc s) (uhE_run hc s)
private theorem scan_run {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCode)
    {lane : Side} {k sm : Nat} (hk : k ≤ 10) (hkn : k < len lane)
    (hsm : sm ≤ total lane) :
    ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 20) →
    Table s lane → r < ∑ j ∈ Finset.range fuel, dc 54 (plain lane) k sm (d + j) → r < 2 ^ 64 →
    s.getReg .x10 = BitVec.ofNat 64 r →
    s.getReg .x11 = BitVec.ofNat 64 (addr lane k (sm - d)) →
    s.getReg .x15 = BitVec.ofNat 64 (addr lane k (dpDegree 54 (plain lane) k)
      + addr lane k 0) → sm-d ≤ dpDegree 54 (plain lane) k →
    let x := find (dc 54 (plain lane) k sm) fuel d r
    ∃ t, Steps image s (7 * (x.1 - d) + 4) (7 * (x.1 - d) + 4) t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 32) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
      t.getReg .x11 = BitVec.ofNat 64 (addr lane k (sm - x.1)) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _, _ => by simp at hr
  | fuel+1,d,r,s,hpc,hdp,hr,hr64,h10,h11,h15,hs => by
    have hd := dc_le hr
    obtain ⟨_, hb, _, hV, _⟩ := limits lane k hkn.le
    obtain ⟨t1,s1,p1,v1,r1,m1⟩ :=
      read_column hc hk hkn (Nat.sub_le sm d |>.trans hsm) hs s hpc hdp h11 h15
    have hmem : count 54 (plain lane) k (sm-d) = dc 54 (plain lane) k sm d := by rw [dc, if_pos hd]
    have hlt : dc 54 (plain lane) k sm d < 2 ^ 64 := by rw [← hmem]; exact count_lt64 (w := 54) (by decide) (by omega) (plain lane) _
    rw [hmem, h10, BitVec.ult, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hlt] at p1
    rw [hmem] at v1
    simp only [decide_eq_true_eq] at p1
    dsimp only
    rw [find]
    by_cases hit : r < dc 54 (plain lane) k sm d
    · rw [if_pos hit] at p1 ⊢
      exact ⟨t1, s1.of_eq (by simp) (by simp), p1, (r1 _ (by decide)).trans h10,
        (r1 _ (by decide)).trans h11, r1.mono (by decide), m1⟩
    · rw [if_neg hit] at p1 ⊢
      have hr' := sum_shift hr hit
      have hd' := dc_le hr'
      obtain ⟨t2,s2,p2,v10,v11,r2,m2⟩ := failed_column hc t1 p1
      have hf := find_spec (dc 54 (plain lane) k sm) fuel (d + 1) _ hr'
      obtain ⟨t3,s3,p3,w10,w11,r3,m3⟩ := scan_run hc hk hkn hsm
        fuel (d+1) (r - dc 54 (plain lane) k sm d) t2 p2
        (fun i hi x hx => by rw [m2, m1]; exact hdp i hi x hx) hr' (by omega)
        (by rw [v10, r1 .x10 (by decide), h10, v1, bv_ofNat_sub (by omega) hr64])
        (by rw [v11, r1 .x11 (by decide), h11, col_prev hd' (by unfold addr; omega)])
        (by rw [r2 .x15 (by decide), r1 .x15 (by decide), h15]) (by omega)
      refine ⟨t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), p3, w10, w11,
        ?_, fun a => by rw [m3, m2, m1]⟩
      exact ((r1.trans r2 (c := [.x5, .x10, .x11]) (by decide) (by decide)).trans r3 (by decide) (by decide))
private theorem enter_run {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCode)
    {lane : Side} {k sm : Nat} (hk : k ≤ 10) (hkn : k < len lane)
    (hsm : sm ≤ total lane) :
    ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 17) →
    Table s lane → r < ∑ j ∈ Finset.range fuel, dc 54 (plain lane) k sm (d + j) → r < 2 ^ 64 →
    s.getReg .x10 = BitVec.ofNat 64 r →
    s.getReg .x11 = BitVec.ofNat 64 (addr lane k (sm - d)) →
    s.getReg .x12 = BitVec.ofNat 64 (addr lane k (dpDegree 54 (plain lane) k)) →
    s.getReg .x15 = BitVec.ofNat 64 (addr lane k (dpDegree 54 (plain lane) k)
      + addr lane k 0) →
    let x := find (dc 54 (plain lane) k sm) fuel d r
    ∃ t j, j ≤ 7 * (x.1 - d) + 5 ∧ Steps image s j j t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 32) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
      t.getReg .x11 = BitVec.ofNat 64 (addr lane k (sm - x.1)) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _, _ => by simp at hr
  | fuel+1,d,r,s,hpc,hdp,hr,hr64,h10,h11,h12,h15 => by
    have hd := dc_le hr
    obtain ⟨_, hb, _, hV, _⟩ := limits lane k hkn.le
    have hD := degree_le lane hk
    obtain ⟨u, su, pu, ru, mu⟩ := uhZ_run hc s hpc
    rw [h12,h11,ofNat_ult (by unfold addr; omega) (by unfold addr; omega)] at pu
    by_cases inside : sm-d ≤ dpDegree 54 (plain lane) k
    · rw [decide_eq_false (by unfold addr; omega)] at pu
      obtain ⟨t, st, pt, t10, t11, rt, mt⟩ := scan_run hc hk hkn hsm
        (fuel+1) d r u (by simpa using pu) (fun i hi x hx => by rw [mu]; exact hdp i hi x hx)
        hr hr64 ((ru _ (by decide)).trans h10) ((ru _ (by decide)).trans h11)
        ((ru _ (by decide)).trans h15) inside
      exact ⟨t, _, by omega, su.trans st, pt, t10, t11, ru.trans rt (by decide) (by decide),
        fun a => (mt a).trans (mu a)⟩
    · rw [decide_eq_true (by unfold addr; omega)] at pu
      have hz : dc 54 (plain lane) k sm d = 0 := by
        rw [dc, if_pos hd, count_outside (w := 54) (by decide) (plain lane) k _ (by omega)]
      have miss : ¬r < dc 54 (plain lane) k sm d := by omega
      have hr' := sum_shift hr miss
      have hd' := dc_le hr'
      have hf := find_spec (dc 54 (plain lane) k sm) fuel (d+1) _ hr'
      obtain ⟨v, sv, pv, v11, rv, mv⟩ := uhSkip_run hc u (by simpa using pu)
      obtain ⟨t, j, hj, st, pt, t10, t11, rt, mt⟩ := enter_run hc hk hkn hsm
        fuel (d+1) (r-dc 54 (plain lane) k sm d) v pv
        (fun i hi x hx => by rw [mv,mu]; exact hdp i hi x hx) hr' (by omega)
        (by rw [rv .x10 (by decide), ru .x10 (by decide), h10, hz, Nat.sub_zero])
        (by rw [v11, ru .x11 (by decide), h11, col_prev hd' (by unfold addr; omega)])
        (by rw [rv .x12 (by decide), ru .x12 (by decide), h12])
        (by rw [rv .x15 (by decide), ru .x15 (by decide), h15])
      dsimp only
      rw [find, if_neg miss]
      refine ⟨t, _, by omega, (su.trans sv).trans st, pt, t10, t11, ?_,
        fun a => by rw [mt, mv, mu]⟩
      exact ((ru.trans rv (c := [.x5,.x10,.x11]) (by decide) (by decide)).trans rt (by decide) (by decide))
def halfClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x30]
theorem digits_run {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCode) (lane : Side) : ∀ (k sm r p : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 0) →
    k ≤ 10 → k < len lane → sm ≤ total lane → Table s lane → r < count 54 (plain lane) (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x31 = BitVec.ofNat 64 (mult lane) → s.getReg .x30 = BitVec.ofNat 64 (slide lane k) →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (cursor lane (k+1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
    s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
      s.getReg .x16 = BitVec.ofNat 64 (cursor lane (k+1) 0) →
    ∃ t j, j ≤ 31 * (k + 1) + 7 * sm ∧ Steps image s j (j + 6*(k+1)) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 41) ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * (k + 1)) ∧ t.getReg .x30 = 0#64 ∧ RegsPreserved halfClob s t ∧ MemEqOutside [(p, p + 8 * (k + 1))] s t ∧
      ∀ i < k + 1, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((digits 54 (plain lane) (k + 1) sm r).getD i 0) := by
  intro k
  have key : ∀ (k sm r p : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 0) →
      k ≤ 10 → k < len lane → sm ≤ total lane → Table s lane → r < count 54 (plain lane) (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x31 = BitVec.ofNat 64 (mult lane) → s.getReg .x30 = BitVec.ofNat 64 (slide lane k) →
      s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (cursor lane (k+1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
      s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
      s.getReg .x16 = BitVec.ofNat 64 (cursor lane (k+1) 0) →
      let x := choice 54 (plain lane) k sm r
      x.1 ≤ sm ∧ x.2 < count 54 (plain lane) k (sm - x.1) ∧ ∃ t j, j ≤ 31 + 7 * x.1 ∧ Steps image s j (j+6) t ∧
        t.pc = (if k = 0 then b + BitVec.ofNat 64 (4 * 41) else b + BitVec.ofNat 64 (4 * 0)) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
        t.getReg .x11 = BitVec.ofNat 64 (cursor lane k (sm - x.1)) ∧ t.getReg .x13 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧ t.getReg .x30 = 0#64 ∧
        t.getReg .x16 = BitVec.ofNat 64 (cursor lane k 0) ∧
        RegsPreserved halfClob s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 p then BitVec.ofNat 64 x.1 else s.getMem a := by
    intro k sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16 x
    obtain ⟨_, hs, _, hV, _⟩ := limits lane k hkn.le
    have hxe : x = find (dc 54 (plain lane) k sm) (widthAt 54 (plain lane) k) 0 r := rfl
    have hr' : r < ∑ j ∈ Finset.range (widthAt 54 (plain lane) k), dc 54 (plain lane) k sm (0 + j) := by simpa only [Nat.zero_add, count_succ] using hr
    obtain ⟨-, -, f3, -⟩ := find_spec _ _ _ _ hr'
    rw [← hxe] at f3
    have hx1 : x.1 ≤ sm := by by_contra h; rw [dc, if_neg h] at f3; omega
    rw [dc, if_pos hx1] at f3
    obtain ⟨t1,s1,p1,a11,a28,a16,a12,a15,r1,m1⟩ := uhA_run hc s hpc
    obtain ⟨ud,ue,_⟩ := row_arith lane k hkn
    rw [h14, h7, h30, ud, h11, addr_prev hkn] at a11 a28
    rw [h14, h7, h30, ud, h16, addr_prev hkn] at a16
    rw [h14, h7, h30, ud, ue, h16, addr_prev hkn, ofNat_add, ent_add] at a12 a15
    rw [ofNat_add] at a15
    obtain ⟨t2,j2,hj2,s2,p2,b10,b11,r2,m2⟩ :=
      enter_run hc hk hkn hsm (widthAt 54 (plain lane) k) 0 r t1 p1
        (fun i hi y hy => by rw [m1]; exact hdp i hi y hy) hr'
        (hr.trans (count_lt64 (w := 54) (by decide) (by omega) (plain lane) _)) ((r1 _ (by decide)).trans h10) a11 a12 a15
    rw [← hxe] at hj2 b10 b11
    obtain ⟨t3, s3, p3, c13, c14, c11, c16, c30, r3, m3⟩ := uhD_run hc t2 p2 (by
      rw [r2 .x13 (by decide), r1 .x13 (by decide), h13]; exact valid8 hp (by unfold MEMORY_BYTES; omega))
    rw [r2 .x14 (by decide), r1 .x14 (by decide), h14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega), Nat.add_sub_cancel] at c14 p3
    rw [r2 .x13 (by decide), r1 .x13 (by decide), h13] at c13 m3
    have he := step lane k (sm - x.1) hkn.le
    rw [b11, r2 .x30 (by decide), r1 .x30 (by decide), h30, he, BitVec.ofNat_add,
        BitVec.add_sub_cancel] at c11
    have he0 := step lane k 0 hkn.le
    rw [r2 .x16 (by decide), a16, r2 .x30 (by decide), r1 .x30 (by decide), h30,
        he0, BitVec.ofNat_add, BitVec.add_sub_cancel] at c16
    refine ⟨hx1, f3, t3, 17+j2+9, by omega, ((s1.trans s2).trans s3).of_eq rfl (by omega), ?_, (r3 _ (by decide)).trans b10, c11,
      c13.trans (ofNat_add p 8), c14, c30, c16, (r1.trans r2 (c := halfClob) (by decide) (by decide)).trans r3 (by decide) (by decide), fun a => ?_⟩
    · rw [p3]
      by_cases h0 : k = 0
      · subst h0; rfl
      · rw [if_neg h0, if_pos (bne_iff_ne.2 (ofNat_ne (b := 0) (by omega) (by omega) h0))]
    · rw [m3, m2, m1]
      congr 1
      rw [r2 .x28 (by decide), a28, b11, bv_ofNat_sub (by unfold addr; omega) (by unfold addr; omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by unfold addr; omega), bv_ofNat_toNat_of_lt (by omega)]
      unfold addr; omega
  induction k with
  | zero =>
    intro sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16
    obtain ⟨h1, h2, t, j1, hj1, s1, p1, -, -, c13, -, c30, -, r1, m1⟩ := key 0 sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16
    generalize hx : choice 54 (plain lane) 0 sm r = x at *
    have hsx : sm = x.1 := by
      simp only [count, Nat.zero_sub, cntCut, cntW] at h2
      split_ifs at h2 <;> omega
    refine ⟨t, j1, by omega, s1.of_eq rfl (by omega), p1, c13, c30, r1, fun a ha => ?_, fun i hi => ?_⟩
    · rw [m1, if_neg]
      rintro rfl
      have := ha _ List.mem_cons_self
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · obtain rfl : i = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, m1, if_pos rfl, digits_succ, hx]; rfl
  | succ k ih =>
    intro sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16
    obtain ⟨h1, h2, t, j1, hj1, s1, p1, c10, c11, c13, c14, c30, c16, r1, m1⟩ := key (k + 1) sm r p s hpc hk hkn hsm hdp hr hp hpe h7 h30 h10 h11 h13 h14 h16
    generalize hx : choice 54 (plain lane) (k + 1) sm r = x at *
    obtain ⟨u, j2, hj2, s2, p2, d13, d30, r2, m2, dg⟩ := ih (sm - x.1) x.2 (p + 8) t p1 (by omega) (by omega) (by omega)
      (fun i hi y hy => by
        obtain ⟨hpl,hsi,_,hV,_⟩ := limits lane i hi
        unfold addr
        rw [m1, if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact hdp i hi y hy) h2 (by omega) (by omega)
      ((r1 _ (by decide)).trans h7)
      (by rw [c30, slide, if_neg (by cases lane <;> simp [len] at hkn ⊢ <;> omega)]) c10 c11 c13 c14 c16
    refine ⟨u, j1+j2, by omega, (s1.trans s2).of_eq rfl (by omega), p2, d13.trans (by congr 1; omega), d30, r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_, fun i hi => ?_⟩
    · have := ha _ List.mem_cons_self
      simp only at this
      rw [m2 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), m1, if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · rw [digits_succ, hx]
      rcases i with _ | i
      · rw [Nat.mul_zero, Nat.add_zero, m2 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega), m1, if_pos rfl]; rfl
      · rw [show p + 8 * (i + 1) = p + 8 + 8 * i by omega, dg i (by omega)]; rfl
theorem half_run {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCode) (lane : Side) (k sm r p : Nat) (s : MachineState) (hpc : s.pc = b)
    (hk : 0 < k) (hk' : k ≤ 11) (hkn : k ≤ len lane) (hsm : sm ≤ total lane) (hdp : Table s lane) (hr : r < count 54 (plain lane) k sm) (hp : p % 8 = 0) (hpe : p + 8 * k ≤ 0x10000)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h11 : s.getReg .x11 = BitVec.ofNat 64 (cursor lane k sm)) (h13 : s.getReg .x13 = BitVec.ofNat 64 p)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 k)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (cursor lane k 0))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (slide lane (k-1)))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (mult lane)) :
    ∃ t j, j ≤ 31 * k + 7 * sm + 1 ∧ Steps image s j (j+6*k) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * k) ∧ t.getReg .x30 = 0#64 ∧ RegsPreserved halfClob s t ∧ MemEqOutside [(p, p + 8 * k)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((digits 54 (plain lane) k sm r).getD i 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one] at h30
  obtain ⟨t2, j2, hj2, s2, p2, b13, b30, r2, m2, dg⟩ := digits_run hc lane k sm r p s
    (by rw [hpc]; exact (BitVec.add_zero b).symm) (by omega) (by omega) hsm hdp hr hp hpe h31 h30
    h10 h11 h13 h14 h16
  have s3 := Steps.of_ret hc 41 rfl t2 p2
  refine ⟨_, j2+1, by omega, (s2.trans s3).of_eq rfl (by omega), ?_, MachineState.getReg_setPC.trans b13,
    MachineState.getReg_setPC.trans b30, fun r h => MachineState.getReg_setPC.trans (r2 r h),
    fun a ha => m2 a ha, dg⟩
  change t2.getReg .x1 &&& ~~~1#64 = _
  rw [r2 .x1 (by decide)]
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- Adapted 2026-12-18 by Kasimir from WotsDpWord and WotsDpUnrank
-- at Sikloon-btc PR 1008, 95b69c39d6fd (PiHiker from matejbester PR 974).
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
def side (u : Bool) : Side := if u then .tail else .regular
theorem dims (u : Bool) : len (side u) = HT0.len u ∧ total (side u) = HT0.target u ∧
    plain (side u) = 8 ∧ HT0.len u - 8 = HT0.cuts u ∧ HT0.len u ≤ 10 ∧
    HT0.target u ≤ 448 := by cases u <;> decide
def sc (u : Bool) (j : Nat) :=
  count 54 0 11 j * count 54 8 (HT0.len u) (HT0.target u - j)
theorem split_math {u : Bool} {rk : Nat} (hrk : rk < HT0.num u) :
    let x := find (sc u) (HT0.target u + 1) 0 rk
    let R := count 54 8 (HT0.len u) (HT0.target u - x.1)
    rk < 2 ^ 128 ∧ rk < ∑ j ∈ Finset.range (HT0.target u + 1), sc u (0 + j) ∧
    x.1 ≤ HT0.target u ∧ x.2 ≤ rk ∧ 0 < R ∧
    x.2 / R < count 54 0 11 x.1 ∧ x.2 % R < R ∧
    Duplex.unrank 54 11 11 (HT0.cuts u) (HT0.len u) (HT0.target u) rk =
      (digits 54 0 11 x.1 (x.2 / R),
       digits 54 8 (HT0.len u) (HT0.target u - x.1) (x.2 % R)) := by
  intro x R
  have hn : HT0.num u < 2^128 := by
    cases u
    · rw [HT0.num_prefix]; decide
    · rw [HT0.num_tail]; decide
  have hc := (dims u).2.2.2.1
  have he : Duplex.block 54 11 11 (HT0.cuts u) (HT0.len u) (HT0.target u) = sc u := by
    funext j
    rw [sc, Duplex.block, count, count, hc]
  have hs : rk < ∑ j ∈ Finset.range (HT0.target u + 1), sc u (0 + j) := by
    rw [HT0.num, Duplex.count, he] at hrk
    simpa only [Nat.zero_add] using hrk
  obtain ⟨-, h2, h3, h4⟩ := find_spec _ _ _ _ hs
  change x.1 < _ at h2
  change x.2 < count 54 0 11 x.1 * R at h3
  change rk = _ + x.2 at h4
  have hR : 0 < R := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h3; simp at h3
  refine ⟨hrk.trans hn, hs, by omega, by omega, hR, (Nat.div_lt_iff_lt_mul hR).2 h3, Nat.mod_lt _ hR, ?_⟩
  have hx : find (sc u) (HT0.target u) 0 rk = x := find_succ _ _ _ _ hs
  simp only [Duplex.unrank, he, hx, digits, R, count, hc, Nat.sub_zero]
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- Adapted 2026-12-18 by Kasimir from PR 1008, 95b69c39d6fd.
-- Modified 2026-12-16 by PiHiker. The earlier verifier retained 53 instructions through the unrank return.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
def packed (u : Bool) : Word :=
  if u then 0x00ff038800ff0fe0#64 else 0x01ff176000ff2560#64
def core : List (BitVec 32) :=
  Survive.unrankCore.take 6 ++
  [0x00fed437#32, 0x77840413#32, 0x00040813#32, 0x00000f13#32, 0x03400f93#32,
   0x02851493#32, 0x0284d493#32, 0x00851893#32, 0x0288d893#32, 0x03855913#32, 0x00990913#32] ++
  (Survive.unrankCore.drop 17).take 28 ++
  [0xff790f13#32, 0x00001fb7#32, 0xc60f8f93#32, 0x03ff0f33#32, 0x03500f93#32, 0xe91ff0ef#32] ++
  Survive.unrankCore.drop 46
structure At (image : Image) (b : Word) : Prop where
  divmod_128_64 : CodeAt image b CODE_divmod_128_64
  unrank_wots : CodeAt image (b + WOTS_unrank_wots) core
  unrank_half : CodeAt image (b + 0x384#64) Survive.halfCode
private def uwP : List (BitVec 32) := core.take 6
private def uwQ : List (BitVec 32) := (core.drop 6).take 11
private def uwA : List (BitVec 32) := (core.drop 17).take 5
private def uwB : List (BitVec 32) := (core.drop 22).take 1
private def uwC : List (BitVec 32) := (core.drop 23).take 1
private def uwD : List (BitVec 32) := (core.drop 24).take 7
private def uwF : List (BitVec 32) := (core.drop 31).take 3
private def uwG : List (BitVec 32) := (core.drop 35).take 5
private def uwH : List (BitVec 32) := (core.drop 41).take 9
private def uwR : List (BitVec 32) := (core.drop 51).take 6
shrincs_block uwPs := symRun {} uwP 0x1000#64 30
shrincs_block uwQs := symRun {} uwQ 0x1000#64 30
shrincs_block uwAs := symRun {} uwA 0x1000#64 30
shrincs_block uwBs := symRun {} uwB 0x1000#64 30
shrincs_block uwCs := symRun {} uwC 0x1000#64 30
shrincs_block uwDs := symRun {} uwD 0x1000#64 30
shrincs_block uwFs := symRun {} uwF 0x1000#64 30
shrincs_block uwGs := symRun {} uwG 0x1000#64 30
shrincs_block uwHs := symRun {} uwH 0x1000#64 30
shrincs_block uwRs := symRun {} uwR 0x1000#64 30
private theorem uwPi : allPcIndep uwP = true := rfl
private theorem uwQi : allPcIndep uwQ = true := rfl
private theorem uwAi : allPcIndep uwA = true := rfl
private theorem uwBi : allPcIndep uwB = true := rfl
private theorem uwCi : allPcIndep uwC = true := rfl
private theorem uwDi : allPcIndep uwD = true := rfl
private theorem uwFi : allPcIndep uwF = true := rfl
private theorem uwGi : allPcIndep uwG = true := rfl
private theorem uwHi : allPcIndep uwH = true := rfl
private theorem uwRi : allPcIndep uwR = true := rfl
section
variable {image : Image} {b : Word} (hc : CodeAt image b core) (s : MachineState)
include hc
theorem uwP_run (hpc : s.pc = b) (hsp : StackOK s 48) : ∃ t S, (s.getReg .x2).toNat = S + 48 ∧ Steps image s 6 6 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 6) ∧
    t.getReg .x2 = BitVec.ofNat 64 S ∧ RegsPreserved [.x2] s t ∧ MemEqOutside [(S, S + 48)] s t ∧
    t.getMem (BitVec.ofNat 64 S) = s.getReg .x1 ∧ t.getMem (BitVec.ofNat 64 (S + 8)) = s.getReg .x8 ∧ t.getMem (BitVec.ofNat 64 (S + 16)) = s.getReg .x9 ∧
    t.getMem (BitVec.ofNat 64 (S + 24)) = s.getReg .x18 ∧ t.getMem (BitVec.ofNat 64 (S + 32)) = s.getReg .x19 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  obtain ⟨S, hS⟩ : ∃ S, (s.getReg .x2).toNat = S + 48 := ⟨(s.getReg .x2).toNat - 48, by omega⟩
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at h3; omega
  have e : ∀ j ≤ 48, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (S + 48 - j) := fun j hj => by rw [bv_add_neg_imm (by omega), hS]
  have e0 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 S := e 48 (by omega)
  have e1 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (S + 8) := e 40 (by omega)
  have e2 : s.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (S + 16) := e 32 (by omega)
  have e3 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (S + 24) := e 24 (by omega)
  have e4 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (S + 32) := e 16 (by omega)
  have h := symRun_reloc uwPs uwPi (by have h := CodeAt.sub hc 0 6 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by
    simp only [Result.obligs, uwPs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e0, e1, e2, e3, e4]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
  have hm : ∀ a, (uwPs.res.st.toState s (uwPs.res.pc.eval s + (b - 0x1000#64))).getMem a = if a = BitVec.ofNat 64 (S + 32) then s.getReg .x19 else
      if a = BitVec.ofNat 64 (S + 24) then s.getReg .x18 else if a = BitVec.ofNat 64 (S + 16) then s.getReg .x9 else
      if a = BitVec.ofNat 64 (S + 8) then s.getReg .x8 else if a = BitVec.ofNat 64 S then s.getReg .x1 else s.getMem a := fun a => by
    simp only [SymState.toState_getMem, uwPs.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3, e4]
  refine ⟨_, S, hS, h, bv_reloc_eq b _ _ rfl, e0, SymState.regsPreserved rfl s _, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ha _ List.mem_cons_self
    simp only at this
    have n : ∀ j < 48, a ≠ BitVec.ofNat 64 (S + j) := fun j hj hq => by rw [hq, bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (n 32 (by omega)), if_neg (n 24 (by omega)), if_neg (n 16 (by omega)), if_neg (n 8 (by omega)), if_neg (show a ≠ BitVec.ofNat 64 S from n 0 (by omega))]
  all_goals
    have n : ∀ i < 48, ∀ j < 48, i ≠ j → BitVec.ofNat 64 (S + i) ≠ BitVec.ofNat 64 (S + j) := fun i hi j hj hq => ofNat_ne (by omega) (by omega) (by omega)
    rw [hm]
  · have n0 : ∀ j < 48, 0 ≠ j → BitVec.ofNat 64 S ≠ BitVec.ofNat 64 (S + j) := n 0 (by omega)
    rw [if_neg (n0 32 (by omega) (by omega)), if_neg (n0 24 (by omega) (by omega)), if_neg (n0 16 (by omega) (by omega)), if_neg (n0 8 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 8 (by omega) 32 (by omega) (by omega)), if_neg (n 8 (by omega) 24 (by omega) (by omega)), if_neg (n 8 (by omega) 16 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 16 (by omega) 32 (by omega) (by omega)), if_neg (n 16 (by omega) 24 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 24 (by omega) 32 (by omega) (by omega)), if_pos rfl]
  · rw [if_pos rfl]
theorem uwQ_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6)) (u : Bool)
    (h10 : s.getReg .x10 = packed u) : ∃ t, Steps image s 11 11 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧
    t.getReg .x8 = BitVec.ofNat 64 (addr .left 11 0) ∧
    t.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u)) ∧
    t.getReg .x18 = BitVec.ofNat 64 (HT0.len u) ∧
    t.getReg .x30 = 0#64 ∧ t.getReg .x31 = 52#64 ∧
    t.getReg .x16 = BitVec.ofNat 64 (addr .left 11 0) ∧
    t.getReg .x17 = BitVec.ofNat 64 (addr (side u) (HT0.len u) 0) ∧
    RegsPreserved [.x8, .x9, .x16, .x17, .x18, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwQs uwQi (CodeAt.sub hc 6 11 (by decide)) s hpc (by
    simp [Result.obligs, uwQs.res, Oblig.all])
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwQs.res, E.eval]), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, uwQs.res, RegFile.get, E.eval, BinOp.eval, h10] <;> clear h h10 <;>
    cases u <;> decide
theorem cmp_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 17)) {r x y : Nat} (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v8 : accessValid (s.getReg .x8) 8 = true) (v9 : accessValid (s.getReg .x9) 8 = true)
    (h8 : s.getMem (s.getReg .x8) = BitVec.ofNat 64 x) (h9 : s.getMem (s.getReg .x9) = BitVec.ofNat 64 y)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ Steps image s k c t ∧ t.pc = (if r < x * y then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 24)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧ t.getReg .x28 = BitVec.ofNat 64 (x * y / 2 ^ 64) ∧ t.getReg .x15 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x15, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have h := symRun_reloc uwAs uwAi (CodeAt.sub hc 17 5 (by decide)) s hpc
    (by simpa [Result.obligs, uwAs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using ⟨v9, v8⟩)
  have p : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).pc =
      if ((s.getReg .x12).ult (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)))) = true then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 22) :=
    br_pc (x := 4152#64) (y := 4116#64) rfl (by decide) (by decide)
  have g7 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x7 = s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9) := rfl
  have g28 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x28 =
    rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)) := rfl
  have g15 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))).getReg .x15 = s.getMem (s.getReg .x9) := rfl
  have rp : RegsPreserved [.x5, .x7, .x15, .x28] s _ := SymState.regsPreserved (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have mp := SymState.memEq_of_nil (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
  have hst : uwAs.res.steps = 5 ∧ uwAs.res.cycles = 11 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h
  generalize uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 17) - 0x1000#64)) = t at *
  rw [h8, h9, e7] at g7
  rw [h8, h9, e28] at g28
  rw [h9] at g15
  rw [h8, h9, e28, h12, ofNat_ult (by omega) (by omega)] at p
  simp only [decide_eq_true_eq] at p
  by_cases c1 : r / 2 ^ 64 < x * y / 2 ^ 64
  · rw [if_pos c1] at p
    exact ⟨t, 5, 11, by omega, by omega, h, by rw [p, if_pos (by omega)], g7, g28, g15, rp, mp⟩
  rw [if_neg c1] at p
  have h' := symRun_reloc uwBs uwBi (CodeAt.sub hc 22 1 (by decide)) t p (by simp [Result.obligs, uwBs.res, Oblig.all])
  have p' : (uwBs.res.st.toState t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64))).pc =
      if (t.getReg .x12 != t.getReg .x28) = true then b + BitVec.ofNat 64 (4 * 24) else b + BitVec.ofNat 64 (4 * 23) :=
    br_pc (x := 4104#64) (y := 4100#64) rfl (by decide) (by decide)
  have rp' : RegsPreserved [] t _ := SymState.regsPreserved (st := uwBs.res.st) rfl t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have mp' := SymState.memEq_of_nil (st := uwBs.res.st) rfl t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have hst : uwBs.res.steps = 1 ∧ uwBs.res.cycles = 1 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h'
  generalize uwBs.res.st.toState t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 22) - 0x1000#64)) = u at *
  have R : ∀ q, u.getReg q = t.getReg q := fun q => rp' q (by simp)
  rw [g28, rp .x12 (by decide), h12] at p'
  by_cases c2 : r / 2 ^ 64 = x * y / 2 ^ 64
  · rw [c2, if_neg (by simp)] at p'
    have h2 := symRun_reloc uwCs uwCi (CodeAt.sub hc 23 1 (by decide)) u p' (by simp [Result.obligs, uwCs.res, Oblig.all])
    have p2 : (uwCs.res.st.toState u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))).pc =
        if (u.getReg .x11).ult (u.getReg .x7) = true then b + BitVec.ofNat 64 (4 * 31) else b + BitVec.ofNat 64 (4 * 24) :=
      br_pc (x := 4128#64) (y := 4100#64) rfl (by decide) (by decide)
    have rp2 : RegsPreserved [] u _ := SymState.regsPreserved (st := uwCs.res.st) rfl u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
    have mp2 := SymState.memEq_of_nil (st := uwCs.res.st) rfl u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
    have hst : uwCs.res.steps = 1 ∧ uwCs.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [hst.1, hst.2] at h2
    generalize uwCs.res.st.toState u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64)) = v at *
    have R2 : ∀ q, v.getReg q = t.getReg q := fun q => (rp2 q (by simp)).trans (R q)
    rw [R, R, g7, rp .x11 (by decide), h11, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at p2
    simp only [decide_eq_true_eq] at p2
    refine ⟨v, _, _, by omega, by omega, (h.trans h').trans h2, ?_, (R2 _).trans g7, (R2 _).trans g28, (R2 _).trans g15,
      fun q hq => (R2 q).trans (rp q hq), fun a => (mp2 a).trans ((mp' a).trans (mp a))⟩
    rw [p2]
    by_cases c3 : r % 2 ^ 64 < x * y % 2 ^ 64
    · rw [if_pos c3, if_pos (by omega)]
    · rw [if_neg c3, if_neg (by omega)]
  · rw [if_pos (bne_iff_ne.2 (ofNat_ne (by omega) (by omega) c2))] at p'
    exact ⟨u, _, _, by omega, by omega, h.trans h', by rw [p', if_neg (by omega)], (R _).trans g7, (R _).trans g28, (R _).trans g15,
      fun q hq => (R q).trans (rp q hq), fun a => (mp' a).trans (mp a)⟩
theorem uwD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 24)) {r P : Nat} (hP : P ≤ r) (hr : r < 2 ^ 128)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 P) (h28 : s.getReg .x28 = BitVec.ofNat 64 (P / 2 ^ 64)) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 17) ∧ t.getReg .x8 = s.getReg .x8 + 8#64 ∧ t.getReg .x9 = s.getReg .x9 - 8#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (r - P) ∧ t.getReg .x12 = BitVec.ofNat 64 ((r - P) / 2 ^ 64) ∧
      RegsPreserved [.x8, .x9, .x11, .x12, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwDs uwDi (CodeAt.sub hc 24 7 (by decide)) s hpc (by simp [Result.obligs, uwDs.res, Oblig.all])
  have hs := u128_sub_eq hP hr
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from fun n => BitVec.eq_of_toNat_eq (by simp)] at hs
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwDs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7]
    exact hs.1
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7, h12, h28]
    exact hs.2
theorem uwF_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 31)) : ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 34) ∧
    t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧ t.getReg .x12 = s.getReg .x15 ∧
    RegsPreserved [.x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwFs uwFi (CodeAt.sub hc 31 3 (by decide)) s hpc (by simp [Result.obligs, uwFs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwFs.res, E.eval]), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
theorem uwG_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 35)) : ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 40) ∧
    t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x11 = s.getReg .x8 ∧ t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
    RegsPreserved [.x11, .x13, .x14, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwGs uwGi (CodeAt.sub hc 35 5 (by decide)) s hpc (by simp [Result.obligs, uwGs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwGs.res, E.eval]), rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
theorem uwH_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 41)) (u : Bool)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 (HT0.len u)) :
    ∃ t, Steps image s 9 12 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 50) ∧
    t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧
    t.getReg .x14 = s.getReg .x18 ∧ t.getReg .x16 = s.getReg .x17 ∧
    t.getReg .x30 = BitVec.ofNat 64 (slide (side u) (HT0.len u - 1)) ∧
    t.getReg .x31 = BitVec.ofNat 64 (mult (side u)) ∧
    RegsPreserved [.x10, .x11, .x14, .x16, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwHs uwHi (CodeAt.sub hc 41 9 (by decide)) s hpc (by simp [Result.obligs, uwHs.res, Oblig.all])
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwHs.res, E.eval]), rfl, rfl, rfl, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, uwHs.res, RegFile.get, E.eval, BinOp.eval, h18] <;> clear h h18 <;>
    cases u <;> decide
theorem uwR_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 51)) {S : Nat} (hS : S % 8 = 0) (hS' : S + 48 ≤ MEMORY_BYTES) (h2 : s.getReg .x2 = BitVec.ofNat 64 S) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = s.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (S + 48) ∧
      t.getReg .x8 = s.getMem (BitVec.ofNat 64 (S + 8)) ∧ t.getReg .x9 = s.getMem (BitVec.ofNat 64 (S + 16)) ∧
      t.getReg .x18 = s.getMem (BitVec.ofNat 64 (S + 24)) ∧ t.getReg .x19 = s.getMem (BitVec.ofNat 64 (S + 32)) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : ∀ j, s.getReg .x2 + BitVec.ofNat 64 j = BitVec.ofNat 64 (S + j) := fun j => by rw [h2, ofNat_add]
  have h := symRun_reloc uwRs uwRi (CodeAt.sub hc 51 6 (by decide)) s hpc (by
    simp only [Result.obligs, uwRs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega),
      by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega)⟩)
  have h' := Steps.of_ret hc 57 rfl (uwRs.res.st.toState s (uwRs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 51) - 0x1000#64)))
    (bv_reloc_off b _ _ _ (by simp [uwRs.res, E.eval]))
  refine ⟨_, h.trans h', ?_, (MachineState.getReg_setPC).trans (e 48), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 8)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 16)), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 24)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 32)),
    fun r hr => (MachineState.getReg_setPC).trans (SymState.regsPreserved (clob := [.x1, .x2, .x8, .x9, .x18, .x19]) rfl s _ r hr), SymState.memEq_of_nil rfl s _⟩
  rw [← h2]; rfl
end
theorem core_run {image : Image} {b : Word} (hc : CodeAt image b core) (u : Bool) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 17) →
    Table s .left → Table s (side u) → r < ∑ j ∈ Finset.range fuel, sc u (d + j) → r < 2 ^ 128 → d + fuel = HT0.target u + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x8 = BitVec.ofNat 64 (addr .left 11 d) → s.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - d)) →
    let x := find (sc u) fuel d r
    ∃ t k c, k ≤ 14 * (x.1 - d) + 7 ∧ c ≤ 20 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 31) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧ t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (addr .left 11 x.1) ∧ t.getReg .x9 = BitVec.ofNat 64 (addr (side u) (HT0.len u) (HT0.target u - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (count 54 8 (HT0.len u) (HT0.target u - x.1)) ∧
      RegsPreserved [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hright, hr, hr128, hf, h11, h12, h8, h9 => by
    intro x
    obtain ⟨hl,ht,hp,_,hg,hV⟩ := dims u
    obtain ⟨_,_,_,_,lb,ll,la,_⟩ := layout .left 11 (by decide)
    obtain ⟨_,_,_,_,rb,rl,ra,_⟩ := layout (side u) (HT0.len u) hl.ge
    have he : addr .left 11 d + 8 ≤ 2 ^ 24 ∧ addr .left 11 d % 8 = 0 ∧ addr (side u) (HT0.len u) (HT0.target u - d) + 8 ≤ 2 ^ 24 ∧ addr (side u) (HT0.len u) (HT0.target u - d) % 8 = 0 ∧ 8 ≤ addr (side u) (HT0.len u) (HT0.target u - d) := by
      unfold addr; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a28, a15, r1, m1⟩ := cmp_run hc s hpc (x := count 54 0 11 d) (y := count 54 8 (HT0.len u) (HT0.target u - d)) hr128
      (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _) (count_lt64 (w := 54) (k := HT0.len u) le_rfl (by omega) 8 _) (by rw [h8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h9]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)) (by rw [h8]; exact hdp 11 (by decide) d (by change d ≤ 448; omega) (Or.inl rfl))
      (by
        rw [h9]
        have e := hright (HT0.len u) hl.ge (HT0.target u - d) (by omega) (Or.inl hl.symm)
        rw [hp] at e
        exact e) h11 h12
    change t1.pc = if r < sc u d then _ else _ at p1
    by_cases hlt : r < sc u d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12, (r1 _ (by decide)).trans h8,
        (r1 _ (by decide)).trans h9, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (sc u) fuel (d + 1) (r - sc u d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b11, b12, r2, m2⟩ := uwD_run hc t1 p1 (P := sc u d) (by omega) hr128 ((r1 _ (by decide)).trans h11)
        ((r1 _ (by decide)).trans h12) a7 a28
      rw [r1 .x8 (by decide), h8] at b8
      rw [r1 .x9 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := core_run hc u fuel (d + 1) (r - sc u d) t2 p2 (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy)
        (fun i hi y hy => by rw [m2, m1]; exact hright i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold addr; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w8, w9, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w8, w9, w15,
        (r1.trans r2 (c := [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- Adapted 2026-12-18 by Kasimir from WotsDpUnrank in PR 1008, 95b69c39d6fd.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
set_option maxRecDepth 8000
theorem addr_eq (b u v w c : Word) (h : u + v + w = c) : b + u + v + w = b + c := by
  rw [← h, BitVec.add_assoc b u v, BitVec.add_assoc b (u + v) w]
def midClob : List Reg := callerClob ++ [.x8, .x9, .x18, .x19]
def result (u : Bool) (rk : Nat) :=
  let v := Duplex.unrank 54 11 11 (HT0.cuts u) (HT0.len u) (HT0.target u) rk
  v.1 ++ v.2
theorem unrank_run {image : Image} {b : Word} (hW : At image b) (s : MachineState)
    (hpc : s.pc = b + WOTS_unrank_wots) (u : Bool) (rk : Nat)
    (hrk : rk < HT0.num u) (hlo : (s.getReg .x2).toNat ≤ base)
    (hdp : Table s .left) (hdr : Table s (side u)) (hsp : StackOK s 48)
    (ha0 : s.getReg .x10 = packed u) (ha1 : s.getReg .x11 = BitVec.ofNat 64 rk)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t k cyc, k ≤ 10800 ∧ cyc ≤ 716 + 37 * (11 + HT0.len u) + 27 * HT0.target u ∧
      Steps image s k cyc t ∧ Ret s t callerClob [(0x1260, 0x1260 + 8 * (11 + HT0.len u)), stk s 48] ∧
      WDigs t (result u rk) (11 + HT0.len u) := by
  have hc := hW.unrank_wots
  have hh := hW.unrank_half
  obtain ⟨hl, ht, hp, _, fg, fV⟩ := dims u
  have fg0 : 9 ≤ HT0.len u := by cases u <;> decide
  obtain ⟨mr, ms, mx, mxr, mR, mq, mm, mU⟩ := split_math hrk
  have hRlt : ∀ j, count 54 8 (HT0.len u) j < 2 ^ 63 := by
    intro j
    refine (count_le ..).trans_lt ?_
    cases u <;> decide
  have hsp' := hsp
  obtain ⟨hs1, hs2, hs3⟩ := hsp'
  obtain ⟨t0, S, hS, s0, p0, a2, r0, m0, q1, q8, q9, q18, q19⟩ := uwP_run hc s hpc hsp
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at hs3; omega
  have keep {a : Side} (h : Table s a) : Table t0 a := by
    intro k hk x hx
    obtain ⟨_,hsi,_,hV,_⟩ := limits a k hk
    have low : base ≤ start a k := by unfold start; omega
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by unfold addr; omega)]
      simp only; unfold addr; omega)]
    exact h k hk x hx
  have d0 := keep hdp
  have dr := keep hdr
  obtain ⟨t1, s1, p1, b8, b9, b18, b30, b31, b16, b17, r1, m1⟩ := uwQ_run hc t0 p0 u ((r0 _ (by decide)).trans ha0)
  obtain ⟨t2, k2, c2, hk2, hc2, s2, p2, c11, c12, c8, c9, c15, r2, m2⟩ := core_run hc u (HT0.target u + 1) 0 rk t1 p1
    (fun k hk x hx => by rw [m1]; exact d0 k hk x hx) (fun k hk x hx => by rw [m1]; exact dr k hk x hx) ms mr (by omega) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha1))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans ha2)) b8 b9
  generalize find (sc u) (HT0.target u + 1) 0 rk = x at *
  specialize hRlt (HT0.target u - x.1)
  generalize hRd : count 54 8 (HT0.len u) (HT0.target u - x.1) = R at *
  obtain ⟨t3, s3, p3, e10, e11, e12, r3, m3⟩ := uwF_run hc t2 p2
  obtain ⟨t4, s4, p4, g1, r4, m4⟩ := call_run hc 34 (w := 0xb4dff0ef#32) rfl rfl t3 p3
  obtain ⟨t5, k5, c5, hk5, hc5, s5, p5, i10, -, i12, r5, m5⟩ := divmod128_64_spec hW.divmod_128_64 t4
    (p4.trans ((addr_eq _ _ _ _ 0#64 (by decide)).trans (BitVec.add_zero b))) (BitVec.ofNat 64 x.2) (BitVec.ofNat 64 (x.2 / 2 ^ 64)) R mR hRlt
    ((r4 _ (by decide)).trans (e10.trans c11)) ((r4 _ (by decide)).trans (e11.trans c12)) ((r4 _ (by decide)).trans (e12.trans c15))
  have hV2 : (BitVec.ofNat 64 x.2).toNat + (BitVec.ofNat 64 (x.2 / 2 ^ 64)).toNat * 2 ^ 64 = x.2 := by
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [hV2] at i10 i12
  rw [Nat.mod_eq_of_lt (mq.trans (count_lt64 (w := 54) (k := 11) le_rfl (by decide) 0 _))] at i10
  rw [g1, bv_ret_align hc] at p5
  obtain ⟨t6, s6, p6, j19, j11, j13, j14, r6, m6⟩ := uwG_run hc t5 p5
  obtain ⟨t7, s7, p7, n1, r7, m7⟩ := call_run hc 40 (w := 0xeb9ff0ef#32) rfl rfl t6 p6
  have M7 : ∀ a, t7.getMem a = t0.getMem a := fun a => by rw [m7, m6, m5, m4, m3, m2, m1]
  have b30' : t7.getReg .x30 = BitVec.ofNat 64 (slide .left (11-1)) := by
    rw [r7 .x30 (by decide), r6 .x30 (by decide), r5 .x30 (by decide), r4 .x30 (by decide),
      r3 .x30 (by decide), r2 .x30 (by decide), b30] <;> rfl
  have b31' : t7.getReg .x31 = BitVec.ofNat 64 (mult .left) := by
    rw [r7 .x31 (by decide), r6 .x31 (by decide), r5 .x31 (by decide), r4 .x31 (by decide),
      r3 .x31 (by decide), r2 .x31 (by decide), b31] <;> rfl
  have b16' : t7.getReg .x16 = BitVec.ofNat 64 (addr .left 11 0) := by
    rw [r7 .x16 (by decide), r6 .x16 (by decide), r5 .x16 (by decide), r4 .x16 (by decide),
      r3 .x16 (by decide), r2 .x16 (by decide), b16]
  obtain ⟨t8, j8, hj8, s8, p8, o13, o30, r8, m8, dg8⟩ := half_run hh .left 11 x.1 (x.2 / R) 0x1260 t7
    (p7.trans (addr_eq _ _ _ _ _ (by decide))) (by decide) (by decide)
    (by decide) (by change x.1 ≤ 448; omega) (fun k hk y hy => by rw [M7]; exact d0 k hk y hy) mq (by decide) (by decide) ((r7 _ (by decide)).trans ((r6 _ (by decide)).trans i10))
    ((r7 _ (by decide)).trans (j11.trans ((r5 _ (by decide)).trans ((r4 _ (by decide)).trans ((r3 _ (by decide)).trans c8)))))
    ((r7 _ (by decide)).trans j13) ((r7 _ (by decide)).trans j14)
    b16' b30' b31'
  rw [n1, bv_ret_align hc] at p8
  have k18 : t8.getReg .x18 = BitVec.ofNat 64 (HT0.len u) := by
    rw [r8 .x18 (by decide), r7 .x18 (by decide), r6 .x18 (by decide), r5 .x18 (by decide), r4 .x18 (by decide), r3 .x18 (by decide), r2 .x18 (by decide), b18]
  obtain ⟨t9, s9, p9, u10, u11, u14, u16, u30, u31, r9, m9⟩ := uwH_run hc t8 p8 u k18
  obtain ⟨t10, s10, p10, v1, r10, m10⟩ := call_run hc 50 (w := 0xe91ff0ef#32) rfl rfl t9 p9
  have M10 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 88 ≤ a.toNat → t10.getMem a = t0.getMem a := fun a ha => by
    rw [m10, m9, m8 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha), M7]
  have R68 : RegsPreserved midClob t2 t8 :=
    (((((r3.trans r4 (c := midClob) (by decide) (by decide)).trans r5 (c := midClob) (by decide) (by decide)).trans r6 (c := midClob) (by decide) (by decide)).trans r7
      (c := midClob) (by decide) (by decide)).trans r8 (c := midClob) (by decide) (by decide))
  have k9 : t8.getReg .x9 = t2.getReg .x9 := by
    rw [r8 .x9 (by decide), r7 .x9 (by decide), r6 .x9 (by decide), r5 .x9 (by decide), r4 .x9 (by decide), r3 .x9 (by decide)]
  have k19 : t8.getReg .x19 = BitVec.ofNat 64 (x.2 % R) := by rw [r8 .x19 (by decide), r7 .x19 (by decide), j19, i12]
  have o30' := (r10 .x30 (by decide)).trans u30
  have o31' := (r10 .x31 (by decide)).trans u31
  have noSlide (x : Nat) : cursor (side u) (HT0.len u) x = addr (side u) (HT0.len u) x := by
    have e : slide (side u) (HT0.len u) = 0 := by cases u <;> decide
    rw [cursor, e, Nat.sub_zero]
  have o16' : t10.getReg .x16 = BitVec.ofNat 64 (cursor (side u) (HT0.len u) 0) := by
    rw [noSlide]
    rw [r10 .x16 (by decide), u16, r8 .x17 (by decide), r7 .x17 (by decide),
      r6 .x17 (by decide), r5 .x17 (by decide), r4 .x17 (by decide), r3 .x17 (by decide),
      r2 .x17 (by decide), b17]
  obtain ⟨t11, j11b, hj11b, s11, p11, -, -, r11, m11, dg11⟩ := half_run hh (side u) (HT0.len u) (HT0.target u - x.1) (x.2 % R) (0x1260 + 8 * 11) t10
    (p10.trans (addr_eq _ _ _ _ _ (by decide))) (by omega) (by omega) hl.ge (by omega)
    (fun k hk y hy => by
      obtain ⟨hpl,hsi,_,hV,_⟩ := limits (side u) k hk
      rw [M10 _ (by rw [bv_ofNat_toNat_of_lt (by unfold addr; omega)]; unfold addr; omega)]
      exact dr k hk y hy) (by rw [hp,hRd]; exact mm) (by omega) (by omega)
    ((r10 _ (by decide)).trans (u10.trans k19))
    (by rw [noSlide]; exact (r10 _ (by decide)).trans (u11.trans (k9.trans c9)))
    ((r10 _ (by decide)).trans ((r9 _ (by decide)).trans o13)) ((r10 _ (by decide)).trans (u14.trans k18))
    o16' o30' o31'
  rw [hp] at dg11
  rw [v1, bv_ret_align hc] at p11
  have M11 : ∀ a : Word, a.toNat < 0x1260 ∨ 0x1260 + 8 * (11 + HT0.len u) ≤ a.toNat → t11.getMem a = t0.getMem a := fun a ha => by
    rw [m11 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), M10 a (by omega)]
  have R11 : RegsPreserved midClob t0 t11 :=
    ((((r1.trans r2 (c := midClob) (by decide) (by decide)).trans R68 (fun _ h => h) (fun _ h => h)).trans r9 (c := midClob) (fun _ h => h) (by decide)).trans r10
      (c := midClob) (fun _ h => h) (by decide)).trans r11 (fun _ h => h) (by decide)
  obtain ⟨t12, s12, p12, w2, w8, w9, w18, w19, r12, m12⟩ := uwR_run hc t11 p11 (S := S) (by omega) (by omega) ((R11 _ (by decide)).trans a2)
  have B : ∀ j < 48, (BitVec.ofNat 64 (S + j)).toNat < 0x1260 ∨ 0x1260 + 8 * (11 + HT0.len u) ≤ (BitVec.ofNat 64 (S + j)).toNat := fun j hj => by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨t12, _, _, ?_, ?_, (((((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans s12,
    ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, fun c hc' => ?_⟩
  · omega
  · omega
  · rw [p12, M11 (BitVec.ofNat 64 S) (B 0 (by omega)), q1]
  · by_cases e2 : r = .x2
    · rw [e2, w2, ← hS]; exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    by_cases e8 : r = .x8
    · rw [e8, w8, M11 _ (B 8 (by omega)), q8]
    by_cases e9 : r = .x9
    · rw [e9, w9, M11 _ (B 16 (by omega)), q9]
    by_cases e18 : r = .x18
    · rw [e18, w18, M11 _ (B 24 (by omega)), q18]
    by_cases e19 : r = .x19
    · rw [e19, w19, M11 _ (B 32 (by omega)), q19]
    have e1 : r ≠ .x1 := by rintro rfl; exact hr (by decide)
    rw [r12 r (by simp [e1, e2, e8, e9, e18, e19]), R11 r (by simp [midClob, hr, e8, e9, e18, e19]), r0 r (by simp [e2])]
  · have h1 := ha _ List.mem_cons_self
    have h2 := ha (stk s 48) (by simp)
    simp only [stk, hS, Nat.add_sub_cancel] at h2
    rw [m12, M11 a h1, m0 a (fun q hq => by rw [List.mem_singleton.1 hq]; exact h2)]
  · have hlen : (digits 54 0 11 x.1 (x.2 / R)).length = 11 := (Bud.unrankCut_bij _ _ _ _ (by omega)).1 mq |>.1
    rw [m12, result, mU, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) : Word) = BitVec.ofNat 64 (0x1260 + 8 * c) from ofNat_add _ _]
    rw [show plain Side.left = 0 from rfl] at dg8
    dsimp only
    by_cases h11 : c < 11
    · rw [List.getD_append _ _ _ _ (by omega), m11 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega),
        m10, m9, dg8 c h11]
    · obtain ⟨j, rfl⟩ : ∃ j, c = 11 + j := ⟨c - 11, by omega⟩
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left, ← dg11 j (by omega)]
      congr 2; omega
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- 2026-12-18, Kasimir. Dispatch arithmetic and final coordinate permutation.
-- from PR 1008, 95b69c39d6fd.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S54F.Row.SelectorClip (regular raw thresholds)
def scanResult (u : Bool) (rk : Nat) :=
  let v := Duplex.unrank 54 11 11 (HT0.cuts u) (HT0.len u) (HT0.target u) rk
  v.1 ++ v.2
def tailRank (i : Nat) : Bool := decide (regular ≤ i)
def localRank (i : Nat) := if tailRank i then i - regular else i
def low (v : Nat) := BitVec.ofNat 64 v
def high (v : Nat) := BitVec.ofNat 64 (v / 2^64)
def adjusted (i : Nat) := high regular +
    (if (low i).ult (low regular) = true then (1 : Word) else 0)
theorem local_valid (i : Nat) (hi : i < N_HTX 0) :
    localRank i < HT0.num (tailRank i) := by
  have hb := hi.trans_le thresholds.2.2.1
  unfold localRank tailRank
  by_cases h : regular ≤ i
  · rw [decide_eq_true h, if_pos rfl, HT0.num_tail]; omega
  · rw [decide_eq_false h, if_neg (by decide), HT0.num_prefix]; omega
theorem dispatch (i : Nat) (hi : i < N_HTX 0) :
    (high i).ult (adjusted i) = !tailRank i := by
  have hi' := hi.trans_le thresholds.2.2.1
  have h := show raw < 2 ^ 127 ∧ regular < 2 ^ 127 by decide
  unfold adjusted tailRank
  unfold high low
  have e : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 regular) = decide (i%2^64 < regular%2^64) := rfl
  rw [e]
  simp only [decide_eq_true_eq]
  split_ifs with hlt
  · change (BitVec.ofNat 64 (i/2^64)).ult
      (BitVec.ofNat 64 (regular/2^64) + BitVec.ofNat 64 1) = _
    rw [ofNat_add, ofNat_ult (by omega) (by omega)]
    by_cases h' : regular ≤ i
    · rw [decide_eq_true h',decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h',decide_eq_true (by omega)]; rfl
  · rw [add_zero, ofNat_ult (by omega) (by omega)]
    by_cases h' : regular ≤ i
    · rw [decide_eq_true h',decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false h',decide_eq_true (by omega)]; rfl
theorem subtract (i : Nat) (hi : i < N_HTX 0) (ht : tailRank i = true) :
    low i - low regular = low (localRank i) ∧
    high i - adjusted i = high (localRank i) := by
  have h := u128_sub_eq (A := i) (B := regular) (of_decide_eq_true ht)
    (hi.trans (by decide))
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from
    fun n => BitVec.eq_of_toNat_eq (by simp)] at h
  rw [localRank, if_pos ht, adjusted, ← sub_sub]
  exact h
def rawPair (u : Bool) (rk : Nat) :=
  Duplex.unrank 54 11 11 (HT0.cuts u) (HT0.len u) (HT0.target u) rk
theorem parts (i : Nat) (hi : i < N_HTX 0) :
    let a := rawPair (tailRank i) (localRank i)
    a.1.length = 11 ∧ a.2.length = HT0.len (tailRank i) ∧
    HT0.vec i = HT0.put (tailRank i) a := by
  intro a
  have he : HT0.valid (tailRank i) a :=
    (Duplex.bij 54 11 11 (HT0.cuts (tailRank i)) (HT0.len (tailRank i)) (HT0.target (tailRank i)) le_rfl (by cases tailRank i <;> decide)).1 (local_valid i hi)
  refine ⟨he.1.1,he.2.1.1,?_⟩
  unfold a rawPair localRank tailRank HT0.vec HT0.join
  by_cases h : regular ≤ i
  · rw [decide_eq_true h, if_pos rfl, if_neg (by omega)]
    rfl
  · rw [decide_eq_false h, if_pos (show i < regular by omega), if_neg (by decide)]
    rfl
def pull (u : Bool) (c : Nat) :=
  if c < 12 ∨ u = true then c else if c = 20 then 12 else c+1
theorem pull_ok (u : Bool) : ∀ c < 21,
    (HT0.fixed u c = true ↔ u = true ∧ c = 20) ∧
    (HT0.fixed u c = false → pull u c < 11 + HT0.len u) ∧
    (c < 11 → pull u c = c) ∧
    (11 ≤ c → pull u c = 11 + HT0.source u c) := by cases u <;> decide
theorem digit (i c : Nat) (hi : i < N_HTX 0) (hc : c < 21) :
    (HT0.digits i).getD c 0 =
      if HT0.fixed (tailRank i) c then 53 else
        (scanResult (tailRank i) (localRank i)).getD (pull (tailRank i) c) 0 := by
  obtain ⟨hl,_,he⟩ := parts i hi
  obtain ⟨hf,_,h1,h2⟩ := pull_ok (tailRank i) c hc
  change (List.ofFn (HT0.vec i)).getD c 0 = _
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hc), List.getElem_ofFn, he]
  generalize tailRank i = u at *
  generalize localRank i = v at *
  change (if c < 11 then (rawPair u v).1.getD c 0 else
      if HT0.fixed u c then 53 else (rawPair u v).2.getD (HT0.source u c) 0) =
    if HT0.fixed u c then 53 else
      ((rawPair u v).1 ++ (rawPair u v).2).getD (pull u c) 0
  by_cases h : c < 11
  · have hn : ¬HT0.fixed u c = true := fun a => by have := (hf.mp a).2; omega
    rw [if_pos h, if_neg hn, h1 h, List.getD_append _ _ _ _ (by omega)]
  · rw [if_neg h]
    split_ifs
    · rfl
    · rw [h2 (by omega), List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left]
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- 2026-12-18, Kasimir. Select a clipped block, call the dual decoder
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S54F.Row.SelectorClip (regular)
set_option maxRecDepth 8000
def metaBase : Nat := 0xfea4c0
def metadata := Survive.wordsLE [regular, regular / 2^64, (packed false).toNat, (packed true).toNat]
theorem metadata_len : metadata.length = 32 := by rw [metadata, Survive.wordsLE_length]; rfl
structure Params (s : MachineState) : Prop where
  a : s.getMem 0xfea4c0#64 = low regular
  b : s.getMem 0xfea4c8#64 = high regular
  c : s.getMem 0xfea4d0#64 = packed false
  d : s.getMem 0xfea4d8#64 = packed true
theorem meta_ok {s : MachineState} (h : Survive.DataAt metadata metaBase s) : Params s := by
  exact ⟨h 0 (by rw [metadata_len]; decide), h 1 (by rw [metadata_len]; decide),
    h 2 (by rw [metadata_len]; decide), h 3 (by rw [metadata_len]; decide)⟩
def entry : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32,
  0x00fea2b7#32, 0x4c028293#32, 0x0002b303#32, 0x0082b383#32, 0x0065be33#32, 0x01c383b3#32, 0x02766263#32,
  0x406585b3#32, 0x40760633#32, 0x0182b503#32,
  0xee9ff0ef#32,
  0x000012b7#32, 0x03500313#32, 0x3062b023#32,
  0x0300006f#32,
  0x0102b503#32,
  0xed1ff0ef#32,
  0x000012b7#32, 0x2c028293#32, 0x0002b303#32, 0x0082b383#32, 0x0072b023#32, 0x00828293#32, 0x0ff2f393#32, 0xfe0398e3#32, 0x0062b023#32,
  0x00013083#32, 0x01010113#32,
  0x00008067#32]
def entryWith (c12 c18 : BitVec 32) : List (BitVec 32) := (entry.set 12 c12).set 18 c18
theorem entryWith_default : entryWith 0xee9ff0ef#32 0xed1ff0ef#32 = entry := by decide
private theorem entry_sub {image : Image} {p : Word} {c12 c18 : BitVec 32}
    (hc : CodeAt image p (entryWith c12 c18)) (i n : Nat)
    (h : i + n ≤ 12 ∨ (13 ≤ i ∧ i + n ≤ 18) ∨ (19 ≤ i ∧ i + n ≤ 31)) :
    CodeAt image (p + BitVec.ofNat 64 (4 * i)) ((entry.drop i).take n) := by
  have hlen : i + n ≤ (entryWith c12 c18).length := by
    simp only [entryWith, List.length_set]
    have : entry.length = 31 := by decide
    omega
  have hs := CodeAt.sub hc i n hlen
  have heq : (((entry.set 12 c12).set 18 c18).drop i).take n = (entry.drop i).take n := by
    apply List.ext_getElem
    · simp [List.length_set]
    · intro k hk1 _
      simp only [List.length_take, List.length_drop, List.length_set] at hk1
      have h12 : 12 ≠ i + k := by omega
      have h18 : 18 ≠ i + k := by omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_set_ne h18, List.getElem_set_ne h12]
  rwa [entryWith, heq] at hs
private def dxPush := (entry.drop 0).take 2
shrincs_block dxPushs := symRun {} dxPush 0x1000#64 40
private theorem dxPushi : allPcIndep dxPush = true := rfl
private def dxCmp := (entry.drop 2).take 7
shrincs_block dxCmps := symRun {} dxCmp 0x1000#64 40
private theorem dxCmpi : allPcIndep dxCmp = true := rfl
private def dxAdjust := (entry.drop 9).take 3
shrincs_block dxAdjusts := symRun {} dxAdjust 0x1000#64 40
private theorem dxAdjusti : allPcIndep dxAdjust = true := rfl
private def dxStore := (entry.drop 13).take 3
shrincs_block dxStores := symRun {} dxStore 0x1000#64 40
private theorem dxStorei : allPcIndep dxStore = true := rfl
private def dxJump := (entry.drop 16).take 1
shrincs_block dxJumps := symRun {} dxJump 0x1000#64 40
private theorem dxJumpi : allPcIndep dxJump = true := rfl
private def dxDirect := (entry.drop 17).take 1
shrincs_block dxDirects := symRun {} dxDirect 0x1000#64 40
private theorem dxDirecti : allPcIndep dxDirect = true := rfl
private def dxRotInit := (entry.drop 19).take 3
shrincs_block dxRotInits := symRun {} dxRotInit 0x1000#64 10
private theorem dxRotIniti : allPcIndep dxRotInit = true := rfl
private def dxRotStep := (entry.drop 22).take 5
shrincs_block dxRotSteps := symRun {} dxRotStep 0x1000#64 10
private theorem dxRotStepi : allPcIndep dxRotStep = true := rfl
private def dxRotEnd := (entry.drop 27).take 1
shrincs_block dxRotEnds := symRun {} dxRotEnd 0x1000#64 10
private theorem dxRotEndi : allPcIndep dxRotEnd = true := rfl
private def dxPop := (entry.drop 28).take 2
shrincs_block dxPops := symRun {} dxPop 0x1000#64 40
private theorem dxPopi : allPcIndep dxPop = true := rfl
section
variable {image : Image} {p : Word} {c12 c18 : BitVec 32} (hc : CodeAt image p (entryWith c12 c18))
include hc
theorem push_run (s : MachineState) (hpc : s.pc = p) (hsp : StackOK s 64) :
    ∃ t S, (s.getReg .x2).toNat = S + 16 ∧ Steps image s 2 2 t ∧
      t.pc = p + BitVec.ofNat 64 (4 * 2) ∧ t.getReg .x2 = BitVec.ofNat 64 S ∧
      RegsPreserved [.x2] s t ∧ MemEqOutside [(S,S+16)] s t ∧
      t.getMem (BitVec.ofNat 64 S) = s.getReg .x1 := by
  obtain ⟨h1,h2,h3⟩ := hsp
  obtain ⟨S,hS⟩ : ∃ S, (s.getReg .x2).toNat = S+16 := ⟨_,(Nat.sub_add_cancel (by omega : 16 ≤ (s.getReg .x2).toNat)).symm⟩
  have e : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 S := by
    rw [show (18446744073709551600#64 : Word) = BitVec.ofNat 64 (2^64-16) from rfl,
        bv_add_neg_imm (by omega), hS, Nat.add_sub_cancel]
  have h := symRun_reloc dxPushs dxPushi
    (by have a := entry_sub hc 0 2 (by decide)
        rwa [show p + BitVec.ofNat 64 (4*0) = p from BitVec.add_zero p] at a) s hpc (by
      simp only [Result.obligs,dxPushs.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,e]
      exact valid8 (by omega) (by omega))
  refine ⟨_, S, hS, h, bv_reloc_eq p _ _ rfl, e, SymState.regsPreserved rfl s _, ?_, ?_⟩
  · intro a ha
    have := ha _ List.mem_cons_self
    simp only at this
    have hn : a ≠ BitVec.ofNat 64 S := by
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at h3; omega)] at this
      omega
    simp [SymState.toState_getMem,dxPushs.res,memEval,Addr.eval,E.eval,e,hn]
  · simp [SymState.toState_getMem,dxPushs.res,memEval,Addr.eval,E.eval,e]
theorem test_run (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4*2))
    (i : Nat) (hi : i < N_HTX 0) (hm : Params s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t, Steps image s 7 7 t ∧
      t.pc = (if tailRank i then p + BitVec.ofNat 64 (4*9) else p + BitVec.ofNat 64 (4*17)) ∧
      t.getReg .x5 = 0xfea4c0#64 ∧ t.getReg .x6 = low regular ∧
      t.getReg .x7 = adjusted i ∧ RegsPreserved [.x5,.x6,.x7,.x28] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc dxCmps dxCmpi (entry_sub hc 2 7 (by decide)) s hpc
    (by simp only [Result.obligs,dxCmps.res,Oblig.all])
  have h6 : s.getMem 0xfea4c0#64 = low regular := hm.a
  have h7 : s.getMem 0xfea4c8#64 = high regular := hm.b
  have ev : (s.getReg .x12).ult (s.getMem 0xfea4c8#64 +
      (if (s.getReg .x11).ult (s.getMem 0xfea4c0#64) = true then (1:Word) else 0)) = !tailRank i := by
    rw [h6,h7,h11,h12]
    exact dispatch i hi
  refine ⟨_,h,?_,rfl,h6,?_,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩
  · have e := br_pc (b:=p) (off:=8#64) (x:=4156#64) (y:=4124#64)
      (dx:=68#64) (dy:=36#64) ev (by decide) (by decide)
    cases ht : tailRank i <;> rw [ht] at e <;> exact e
  · change s.getMem 0xfea4c8#64 +
      (if (s.getReg .x11).ult (s.getMem 0xfea4c0#64) = true then (1:Word) else 0) = _
    rw [h6,h7,h11]
    rfl
theorem adjust_run (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4*9))
    (i : Nat) (hi : i < N_HTX 0) (ht : tailRank i = true) (hm : Params s)
    (h5 : s.getReg .x5 = 0xfea4c0#64) (h6 : s.getReg .x6 = low regular)
    (h7 : s.getReg .x7 = adjusted i)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = p + BitVec.ofNat 64 (4*12) ∧
      t.getReg .x10 = packed true ∧ t.getReg .x11 = low (localRank i) ∧
      t.getReg .x12 = high (localRank i) ∧ RegsPreserved [.x10,.x11,.x12] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc dxAdjusts dxAdjusti (entry_sub hc 9 3 (by decide)) s hpc
    (by simp only [Result.obligs,dxAdjusts.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]; decide +kernel)
  refine ⟨_,h,bv_reloc_off p _ _ _ (by simp [dxAdjusts.res,E.eval]),?_,?_,?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · change s.getMem (s.getReg .x5 + 24#64) = _
    rw [h5]; exact hm.d
  · change s.getReg .x11 - s.getReg .x6 = _
    rw [h11,h6]
    exact (subtract i hi ht).1
  · change s.getReg .x12 - s.getReg .x7 = _
    rw [h12,h7]
    exact (subtract i hi ht).2
theorem direct_run (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4*17))
    (hm : Params s) (h5 : s.getReg .x5 = 0xfea4c0#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4*18) ∧
      t.getReg .x10 = packed false ∧ RegsPreserved [.x10] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc dxDirects dxDirecti (entry_sub hc 17 1 (by decide)) s hpc
    (by simp only [Result.obligs,dxDirects.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h5]; decide +kernel)
  refine ⟨_,h,bv_reloc_off p _ _ _ (by simp [dxDirects.res,E.eval]),?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  change s.getMem (s.getReg .x5 + 16#64) = _
  rw [h5]
  exact hm.c
theorem pop_run (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4*28))
    (S : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 S)
    (hS : S % 8 = 0) (hS' : S+16 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = s.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (S+16) ∧ RegsPreserved [.x1,.x2] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc dxPops dxPopi (entry_sub hc 28 2 (by decide)) s hpc
    (by simp only [Result.obligs,dxPops.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h2,BitVec.add_zero]
        exact valid8 hS (by omega))
  have h' := Steps.of_ret hc 30 (by simp [entryWith, entry]) (dxPops.res.st.toState s
    (dxPops.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 28) - 0x1000#64)))
    (bv_reloc_off p _ _ _ (by simp [dxPops.res,E.eval]))
  refine ⟨_, h.trans h', ?_, MachineState.getReg_setPC.trans ?_,
    fun r hr => (MachineState.getReg_setPC).trans
      (SymState.regsPreserved (clob := [.x1,.x2]) rfl s _ r hr), SymState.memEq_of_nil rfl s _⟩
  · rw [← h2]; rfl
  · change s.getReg .x2 + 16#64 = _
    rw [h2]
    exact ofNat_add S 16
end
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- 2026-12-18, Kasimir. Reassemble the final HT0 digit at slot 20.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S54F.Row.SelectorClip (regular)
set_option maxRecDepth 8000
def Restore (u : Bool) (s t : MachineState) : Prop :=
  RegsPreserved [.x5,.x6,.x7] s t ∧
  MemEqOutside [(0x1260,0x1308)] s t ∧
  ∀ c < 21, t.getMem (BitVec.ofNat 64 (0x1260+8*c)) =
    if HT0.fixed u c then 53#64 else s.getMem (BitVec.ofNat 64 (0x1260+8*pull u c))
theorem restored (i : Nat) (hi : i < N_HTX 0) {s t : MachineState}
    (h : Restore (tailRank i) s t)
    (hd : WDigs s (result (tailRank i) (localRank i)) (11 + HT0.len (tailRank i))) :
    WDigs t (HT0.digits i) 21 := by
  intro c hc
  rw [digit _ _ hi hc, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*c) : Word) =
    BitVec.ofNat 64 (0x1260+8*c) from ofNat_add _ _, h.2.2 _ hc]
  split_ifs with hfix
  · rfl
  · have a := hd _ ((pull_ok _ _ hc).2.1 (Bool.eq_false_iff.mpr hfix))
    rw [show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*pull (tailRank i) c) : Word) =
      BitVec.ofNat 64 (0x1260+8*pull (tailRank i) c) from ofNat_add _ _] at a
    exact a
section
variable {image : Image} {p : Word} {c12 c18 : BitVec 32} (hc : CodeAt image p (entryWith c12 c18))
include hc
private theorem rot_loop (rem : Nat) (hrem : rem ≤ 8) :
    ∀ {k : Nat} (hk : k + rem = 8) (s : MachineState),
      s.pc = p + BitVec.ofNat 64 (4*22) →
      s.getReg .x5 = BitVec.ofNat 64 (0x12c0 + 8*k) →
      ∃ t, Steps image s (5 * rem) (5 * rem) t ∧
        t.pc = (if rem = 0 then p + BitVec.ofNat 64 (4*22) else p + BitVec.ofNat 64 (4*27)) ∧
        t.getReg .x5 = BitVec.ofNat 64 (0x12c0 + 8*(k + rem)) ∧
        RegsPreserved [.x5,.x7] s t ∧
        (∀ a : Word, (a.toNat < 0x12c0 + 8*k ∨ 0x12c0 + 8*(k + rem) ≤ a.toNat) → t.getMem a = s.getMem a) ∧
        (∀ j, k ≤ j → j < k + rem →
          t.getMem (BitVec.ofNat 64 (0x12c0 + 8*j)) = s.getMem (BitVec.ofNat 64 (0x12c0 + 8*(j + 1)))) := by
  induction rem with
  | zero =>
    intro k hk s hpc h5
    exact ⟨s, Steps.refl s, hpc, by simpa using h5, fun _ _ => rfl, fun _ _ => rfl, fun _ h1 h2 => by omega⟩
  | succ r ih =>
    intro k hk s hpc h5
    have hstep : Steps image s 5 5 (dxRotSteps.res.st.toState s
        (dxRotSteps.res.pc.eval s + (p + BitVec.ofNat 64 (4*22) - 0x1000#64))) :=
      symRun_reloc dxRotSteps dxRotStepi (entry_sub hc 22 5 (by decide)) s hpc (by
        simp only [Result.obligs, dxRotSteps.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
        have h1 : BitVec.ofNat 64 (0x12c0 + 8*k) + 8#64 = BitVec.ofNat 64 (0x12c0 + 8*(k + 1)) := by
          rw [ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
        rw [h1]
        exact ⟨valid8 (by omega) (by unfold MEMORY_BYTES; omega),
               valid8 (by omega) (by unfold MEMORY_BYTES; omega)⟩)
    let u := dxRotSteps.res.st.toState s (dxRotSteps.res.pc.eval s + (p + BitVec.ofNat 64 (4*22) - 0x1000#64))
    have hu5 : u.getReg .x5 = BitVec.ofNat 64 (0x12c0 + 8*(k + 1)) := by
      simp only [u, SymState.toState_getReg, dxRotSteps.res, RegFile.get, E.eval, BinOp.eval, h5]
      rw [ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hup_and : (BitVec.ofNat 64 (0x12c0 + 8*k) + 8#64) &&& 255#64 = BitVec.ofNat 64 ((0x12c0 + 8*(k + 1)) % 256) := by
      apply BitVec.eq_of_toNat_eq
      rw [ofNat_add, BitVec.toNat_and]; simp only [BitVec.toNat_ofNat]
      have : (0x12c0 + 8*k + 8) % 2^64 = 0x12c0 + 8*(k + 1) := by omega
      rw [this]; clear this
      have : 255 % 2^64 = 255 := by decide
      rw [this, Nat.and_two_pow_sub_one_eq_mod (n := 8)]; omega
    have hmod_zero : ((0x12c0 + 8*(k + 1)) % 256 = 0) ↔ r = 0 := by omega
    have hupc : u.pc = if r = 0 then p + BitVec.ofNat 64 (4*27) else p + BitVec.ofNat 64 (4*22) := by
      simp only [u, SymState.toState_pc, dxRotSteps.res, E.eval, BinOp.eval, CmpOp.eval, h5]
      rw [hup_and]
      by_cases hr0 : r = 0
      · have hz : (BitVec.ofNat 64 ((0x12c0 + 8*(k + 1)) % 256) != 0#64) = false := by
          rw [hmod_zero.mpr hr0]; rfl
        rw [if_pos hr0, hz]; exact bv_reloc_off p _ _ _ rfl
      · have hnz : (BitVec.ofNat 64 ((0x12c0 + 8*(k + 1)) % 256) != 0#64) = true := by
          have hpos : 0 < (0x12c0 + 8*(k + 1)) % 256 ∧ (0x12c0 + 8*(k + 1)) % 256 < 256 := by omega
          simp only [bne_iff_ne, ne_eq]
          intro hq
          have := congrArg BitVec.toNat hq
          simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at this
          omega
        rw [if_neg hr0, hnz]; exact bv_reloc_off p _ _ _ rfl
    have hum : ∀ a : Word, u.getMem a =
        if a = BitVec.ofNat 64 (0x12c0 + 8*k) then s.getMem (BitVec.ofNat 64 (0x12c0 + 8*(k + 1))) else s.getMem a := by
      intro a
      simp only [u, SymState.toState_getMem, dxRotSteps.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, BitVec.add_zero]
      rw [ofNat_add, show 0x12c0 + 8 * k + 8 = 0x12c0 + 8 * (k + 1) by omega]
    have hupres : RegsPreserved [.x5,.x7] s u := SymState.regsPreserved rfl s _
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hstep, by simpa using hupc, hu5, hupres, ?_, ?_⟩
      · intro a ha
        rw [hum a, if_neg]
        intro hq; subst hq
        have : (BitVec.ofNat 64 (0x12c0 + 8*k)).toNat = 0x12c0 + 8*k := bv_ofNat_toNat_of_lt (by omega)
        omega
      · intro j hj1 hj2
        have hjk : j = k := by omega
        subst hjk
        rw [hum, if_pos rfl]
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrest, htpc, ht5, htpres, htm_out, htm_in⟩ := ih (by omega) (k := k + 1) (by omega) u hupc hu5
      rw [if_neg (Nat.succ_ne_zero r')] at htpc
      refine ⟨t, Steps.of_eq (hstep.trans hrest) (by omega) (by omega),
        by simpa using htpc,
        by rw [ht5]; exact congrArg (BitVec.ofNat 64) (by omega),
        fun reg hreg => (htpres reg hreg).trans (hupres reg hreg), ?_, ?_⟩
      · intro a ha
        rw [htm_out a (by omega), hum a, if_neg]
        intro hq; subst hq
        have : (BitVec.ofNat 64 (0x12c0 + 8*k)).toNat = 0x12c0 + 8*k := bv_ofNat_toNat_of_lt (by omega)
        omega
      · intro j hj1 hj2
        by_cases hjk : j = k
        · subst hjk
          rw [htm_out _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hum, if_pos rfl]
        · rw [htm_in j (by omega) (by omega), hum, if_neg]
          intro hq
          have := congrArg BitVec.toNat hq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
          omega

theorem rotate_run (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4*19)) :
    ∃ t, Steps image s 44 44 t ∧ t.pc = p + BitVec.ofNat 64 (4*28) ∧ Restore false s t := by
  have hi := symRun_reloc dxRotInits dxRotIniti (entry_sub hc 19 3 (by decide)) s hpc (by
    simp only [Result.obligs, dxRotInits.res, Oblig.all])
  let u1 := dxRotInits.res.st.toState s (dxRotInits.res.pc.eval s + (p + BitVec.ofNat 64 (4*19) - 0x1000#64))
  have hu1_pc : u1.pc = p + BitVec.ofNat 64 (4*22) := bv_reloc_off p _ _ _ (by simp [dxRotInits.res, E.eval])
  have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (0x12c0 + 8*0) := rfl
  have hu1_6 : u1.getReg .x6 = s.getMem 4800#64 := rfl
  have hu1_m : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_p : RegsPreserved [.x5,.x6] s u1 := SymState.regsPreserved rfl s _
  obtain ⟨u2, hlp, hu2_pc, hu2_5, hu2_p, hu2_out, hu2_in⟩ := rot_loop hc 8 le_rfl (k := 0) rfl u1 hu1_pc hu1_5
  rw [if_neg (by decide)] at hu2_pc
  have hu2_5' : u2.getReg .x5 = 0x1300#64 := hu2_5
  have hu2_6 : u2.getReg .x6 = s.getMem 4800#64 := (hu2_p .x6 (by decide)).trans hu1_6
  have he := symRun_reloc dxRotEnds dxRotEndi (entry_sub hc 27 1 (by decide)) u2 hu2_pc (by
    simp only [Result.obligs, dxRotEnds.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_5', BitVec.add_zero]; decide)
  let t := dxRotEnds.res.st.toState u2 (dxRotEnds.res.pc.eval u2 + (p + BitVec.ofNat 64 (4*27) - 0x1000#64))
  have ht_pc : t.pc = p + BitVec.ofNat 64 (4*28) := bv_reloc_off p _ _ _ (by simp [dxRotEnds.res, E.eval])
  have ht_p : RegsPreserved [.x5,.x6,.x7] s t := fun r hr =>
    (SymState.regsPreserved (clob := []) rfl u2 _ r (by simp)).trans
      ((hu2_p r (by simp at hr ⊢; tauto)).trans (hu1_p r (by simp at hr ⊢; tauto)))
  have ht_m : ∀ a : Word, t.getMem a = if a = 0x1300#64 then s.getMem 4800#64 else u2.getMem a := by
    intro a
    simp only [t, SymState.toState_getMem, dxRotEnds.res, memEval, Addr.eval, E.eval, hu2_5', hu2_6, BitVec.add_zero]
  refine ⟨t, Steps.of_eq ((hi.trans hlp).trans he) (by decide) (by decide), ht_pc, ht_p, ?_, ?_⟩
  · intro a ha
    have hn := ha _ List.mem_cons_self
    simp only at hn
    rw [ht_m a, if_neg (by rintro rfl; revert hn; decide), hu2_out a (by omega), hu1_m a]
  · intro c hc'
    interval_cases c
    all_goals first
      | (rw [ht_m, if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl)
      | (rw [ht_m, if_pos (by decide)]; rfl)
      | (rw [ht_m, if_neg (by decide)];
         first
         | exact (hu2_in 0 (by decide) (by decide)).trans (hu1_m _)
         | exact (hu2_in 1 (by decide) (by decide)).trans (hu1_m _)
         | exact (hu2_in 2 (by decide) (by decide)).trans (hu1_m _)
         | exact (hu2_in 3 (by decide) (by decide)).trans (hu1_m _)
         | exact (hu2_in 4 (by decide) (by decide)).trans (hu1_m _)
         | exact (hu2_in 5 (by decide) (by decide)).trans (hu1_m _)
         | exact (hu2_in 6 (by decide) (by decide)).trans (hu1_m _)
         | exact (hu2_in 7 (by decide) (by decide)).trans (hu1_m _))
theorem store_run (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4*13)) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = p + BitVec.ofNat 64 (4*28) ∧ Restore true s t := by
  have h := symRun_reloc dxStores dxStorei (entry_sub hc 13 3 (by decide)) s hpc
    (by simp only [Result.obligs,dxStores.res,Oblig.all])
  have hj := symRun_reloc dxJumps dxJumpi (entry_sub hc 16 1 (by decide))
    (dxStores.res.st.toState s (dxStores.res.pc.eval s + (p + BitVec.ofNat 64 (4*13) - 0x1000#64)))
    (bv_reloc_off p _ _ _ (by simp [dxStores.res,E.eval]))
    (by simp only [Result.obligs,dxJumps.res,Oblig.all])
  refine ⟨_,h.trans hj,bv_reloc_off p _ _ _ (by simp [dxJumps.res,E.eval]),?_,?_,?_⟩
  · intro j hj'
    exact (SymState.regsPreserved (st:=dxJumps.res.st) (clob:=[.x5,.x6,.x7]) rfl _ _ j hj').trans
      (SymState.regsPreserved (st:=dxStores.res.st) (clob:=[.x5,.x6,.x7]) rfl _ _ j hj')
  · intro a ha
    have hn := ha _ List.mem_cons_self
    simp only at hn
    change (if a = 4864#64 then 53#64 else s.getMem a) = s.getMem a
    have ne (x : Word) (hx : 4704 ≤ x.toNat ∧ x.toNat < 4872) : a ≠ x := by rintro rfl; omega
    rw [if_neg (ne 4864#64 (by decide))]
  · intro c hc'
    interval_cases c <;> rfl
end
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- 2026-12-18, Kasimir. Both entry paths agree on the rank ABI.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
def callIndex (u : Bool) := if u then 12 else 18
def entryPC (b : Word) := b + 0x514#64
def preClob : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x28]
theorem Params.keep {s t : MachineState} (hm : Params s) (h : ∀ a, t.getMem a = s.getMem a) :
    Params t := ⟨(h _).trans hm.a,(h _).trans hm.b,(h _).trans hm.c,(h _).trans hm.d⟩
theorem select_run {image : Image} {p : Word} {c12 c18 : BitVec 32} (hc : CodeAt image p (entryWith c12 c18))
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4*2))
    (i : Nat) (hi : i < N_HTX 0) (hm : Params s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k, k ≤ 10 ∧ Steps image s k k t ∧
      t.pc = p + BitVec.ofNat 64 (4 * callIndex (tailRank i)) ∧
      t.getReg .x10 = packed (tailRank i) ∧ t.getReg .x11 = low (localRank i) ∧
      t.getReg .x12 = high (localRank i) ∧ RegsPreserved preClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨q,hq,pq,q5,q6,q7,rq,mq⟩ := test_run hc s hpc i hi hm h11 h12
  have q11 := (rq .x11 (by decide)).trans h11
  have q12 := (rq .x12 (by decide)).trans h12
  cases hu : tailRank i with
  | false =>
    rw [hu, if_neg (by decide)] at pq
    obtain ⟨t,ht,pt,t10,rt,mt⟩ := direct_run hc q pq (hm.keep mq) q5
    rw [show localRank i = i by rw [localRank,if_neg (by rw [hu]; decide)]]
    exact ⟨t,8,by decide,hq.trans ht,pt,t10,(rt _ (by decide)).trans q11,
      (rt _ (by decide)).trans q12,rq.trans rt (by decide) (by decide),fun a => (mt a).trans (mq a)⟩
  | true =>
    rw [hu, if_pos rfl] at pq
    obtain ⟨t,ht,pt,t10,t11,t12,rt,mt⟩ :=
      adjust_run hc q pq i hi hu (hm.keep mq) q5 q6 q7 q11 q12
    exact ⟨t,10,by decide,hq.trans ht,pt,t10,t11,t12,
      rq.trans rt (by decide) (by decide),fun a => (mt a).trans (mq a)⟩
theorem invoke {image : Image} {b : Word} (hc : CodeAt image (entryPC b) entry)
    (u : Bool) (s : MachineState) (hpc : s.pc = entryPC b + BitVec.ofNat 64 (4 * callIndex u)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = b + WOTS_unrank_wots ∧
      t.getReg .x1 = entryPC b + BitVec.ofNat 64 (4 * (callIndex u + 1)) ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  cases u with
  | false =>
    obtain ⟨t,h,p,a,r,m⟩ := call_run hc 18 (w := 0xed1ff0ef#32) rfl rfl s hpc
    exact ⟨t,h,p.trans (addr_eq b 0x514#64 _ _ _ (by decide)),a,r,m⟩
  | true =>
    obtain ⟨t,h,p,a,r,m⟩ := call_run hc 12 (w := 0xee9ff0ef#32) rfl rfl s hpc
    exact ⟨t,h,p.trans (addr_eq b 0x514#64 _ _ _ (by decide)),a,r,m⟩
theorem finish_run {image : Image} {p : Word} {c12 c18 : BitVec 32} (hc : CodeAt image p (entryWith c12 c18))
    (u : Bool) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * (callIndex u + 1))) :
    ∃ t k, k ≤ 44 ∧ Steps image s k k t ∧ t.pc = p + BitVec.ofNat 64 (4 * 28) ∧
    Restore u s t := by
  cases u with
  | false =>
    obtain ⟨t,h,p,r⟩ := rotate_run hc s hpc
    exact ⟨t,44,by decide,h,p,r⟩
  | true =>
    obtain ⟨t,h,p,r⟩ := store_run hc s hpc
    exact ⟨t,4,by decide,h,p,r⟩

open ShrincsGolfCandidate.S54F.Row.SelectorClip (regular)
def entry27 : List (BitVec 32) := [
  0xff010113#32, 0x00113023#32,
  0x00fea2b7#32, 0x4c028293#32, 0x0002b303#32, 0x0082b383#32, 0x0065be33#32, 0x01c383b3#32, 0x0102b503#32, 0x00766863#32,
  0x406585b3#32, 0x40760633#32, 0x0182b503#32,
  0x000000ef#32,
  0x0086f393#32, 0x407686b3#32, 0x00038e63#32,
  0xfc068293#32, 0x0002bf83#32,
  0x0082b383#32, 0x0072b023#32, 0x00828293#32, 0xfed29ae3#32,
  0x01f6b023#32,
  0x00013083#32, 0x01010113#32,
  0x00008067#32]
def entry27With (c13 : BitVec 32) : List (BitVec 32) := entry27.set 13 c13
private theorem entry27_sub {image : Image} {p : Word} {c13 : BitVec 32}
    (hc : CodeAt image p (entry27With c13)) (i n : Nat)
    (h : i + n ≤ 13 ∨ (14 ≤ i ∧ i + n ≤ 27)) :
    CodeAt image (p + BitVec.ofNat 64 (4 * i)) ((entry27.drop i).take n) := by
  have hlen : i + n ≤ (entry27With c13).length := by
    simp only [entry27With, List.length_set]
    have : entry27.length = 27 := by decide
    omega
  have hs := CodeAt.sub hc i n hlen
  have heq : ((entry27.set 13 c13).drop i).take n = (entry27.drop i).take n := by
    apply List.ext_getElem
    · simp [List.length_set]
    · intro k hk1 _
      simp only [List.length_take, List.length_drop, List.length_set] at hk1
      have h13 : 13 ≠ i + k := by omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_set_ne h13]
  rwa [entry27With, heq] at hs
private def dx27Push := (entry27.drop 0).take 2
shrincs_block dx27Pushs := symRun {} dx27Push 0x1000#64 20
private theorem dx27Pushi : allPcIndep dx27Push = true := rfl
private def dx27Cmp := (entry27.drop 2).take 8
shrincs_block dx27Cmps := symRun {} dx27Cmp 0x1000#64 20
private theorem dx27Cmpi : allPcIndep dx27Cmp = true := rfl
private def dx27Adj := (entry27.drop 10).take 3
shrincs_block dx27Adjs := symRun {} dx27Adj 0x1000#64 20
private theorem dx27Adji : allPcIndep dx27Adj = true := rfl
private def dx27Chk := (entry27.drop 14).take 3
shrincs_block dx27Chks := symRun {} dx27Chk 0x1000#64 20
private theorem dx27Chki : allPcIndep dx27Chk = true := rfl
private def dx27RotInit := (entry27.drop 17).take 2
shrincs_block dx27RotInits := symRun {} dx27RotInit 0x1000#64 10
private theorem dx27RotIniti : allPcIndep dx27RotInit = true := rfl
private def dx27RotStep := (entry27.drop 19).take 4
shrincs_block dx27RotSteps := symRun {} dx27RotStep 0x1000#64 10
private theorem dx27RotStepi : allPcIndep dx27RotStep = true := rfl
private def dx27Store := (entry27.drop 23).take 1
shrincs_block dx27Stores := symRun {} dx27Store 0x1000#64 10
private theorem dx27Storei : allPcIndep dx27Store = true := rfl
private def dx27Pop := (entry27.drop 24).take 2
shrincs_block dx27Pops := symRun {} dx27Pop 0x1000#64 20
private theorem dx27Popi : allPcIndep dx27Pop = true := rfl
def Restore27 (u : Bool) (s t : MachineState) : Prop :=
  RegsPreserved [.x5,.x7,.x13,.x31] s t ∧
  MemEqOutside [(0x1260,0x1308)] s t ∧
  ∀ c < 21, t.getMem (BitVec.ofNat 64 (0x1260+8*c)) =
    if HT0.fixed u c then 53#64 else s.getMem (BitVec.ofNat 64 (0x1260+8*pull u c))
theorem restored27 (i : Nat) (hi : i < N_HTX 0) {s t : MachineState}
    (h : Restore27 (tailRank i) s t)
    (hd : WDigs s (result (tailRank i) (localRank i)) (11 + HT0.len (tailRank i))) :
    WDigs t (HT0.digits i) 21 := by
  intro c hc
  rw [digit _ _ hi hc, show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*c) : Word) =
    BitVec.ofNat 64 (0x1260+8*c) from ofNat_add _ _, h.2.2 _ hc]
  split_ifs with hfix
  · rfl
  · have a := hd _ ((pull_ok _ _ hc).2.1 (Bool.eq_false_iff.mpr hfix))
    rw [show (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8*pull (tailRank i) c) : Word) =
      BitVec.ofNat 64 (0x1260+8*pull (tailRank i) c) from ofNat_add _ _] at a
    exact a
section
variable {image : Image} {p : Word} {c13 : BitVec 32} (hc : CodeAt image p (entry27With c13))
include hc
theorem push27_run (s : MachineState) (hpc : s.pc = p) (hsp : StackOK s 64) :
    ∃ t S, (s.getReg .x2).toNat = S + 16 ∧ Steps image s 2 2 t ∧
      t.pc = p + BitVec.ofNat 64 (4 * 2) ∧ t.getReg .x2 = BitVec.ofNat 64 S ∧
      RegsPreserved [.x2] s t ∧ MemEqOutside [(S,S+16)] s t ∧
      t.getMem (BitVec.ofNat 64 S) = s.getReg .x1 := by
  obtain ⟨h1,h2,h3⟩ := hsp
  obtain ⟨S,hS⟩ : ∃ S, (s.getReg .x2).toNat = S+16 := ⟨_,(Nat.sub_add_cancel (by omega : 16 ≤ (s.getReg .x2).toNat)).symm⟩
  have e : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 S := by
    rw [show (18446744073709551600#64 : Word) = BitVec.ofNat 64 (2^64-16) from rfl,
        bv_add_neg_imm (by omega), hS, Nat.add_sub_cancel]
  have h := symRun_reloc dx27Pushs dx27Pushi
    (by have a := entry27_sub hc 0 2 (by decide)
        rwa [show p + BitVec.ofNat 64 (4*0) = p from BitVec.add_zero p] at a) s hpc
    (by
      simp only [Result.obligs,dx27Pushs.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero,e]
      exact valid8 (by omega) (by omega))
  refine ⟨_, S, hS, h, bv_reloc_eq p _ _ rfl, e, SymState.regsPreserved rfl s _, ?_, ?_⟩
  · intro a ha
    have := ha _ List.mem_cons_self
    simp only at this
    have hn : a ≠ BitVec.ofNat 64 S := by
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at h3; omega)] at this
      omega
    simp [SymState.toState_getMem,dx27Pushs.res,memEval,Addr.eval,E.eval,e,hn]
  · simp [SymState.toState_getMem,dx27Pushs.res,memEval,Addr.eval,E.eval,e]
theorem select27_run (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4*2))
    (i : Nat) (hi : i < N_HTX 0) (hm : Params s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k, k ≤ 11 ∧ Steps image s k k t ∧
      t.pc = p + BitVec.ofNat 64 (4 * 13) ∧
      t.getReg .x10 = packed (tailRank i) ∧ t.getReg .x11 = low (localRank i) ∧
      t.getReg .x12 = high (localRank i) ∧ RegsPreserved preClob s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc dx27Cmps dx27Cmpi (entry27_sub hc 2 8 (by decide)) s hpc
    (by simp only [Result.obligs,dx27Cmps.res,Oblig.all])
  let q := dx27Cmps.res.st.toState s (dx27Cmps.res.pc.eval s + (p + BitVec.ofNat 64 (4*2) - 0x1000#64))
  have h6 : s.getMem 0xfea4c0#64 = low regular := hm.a
  have h7 : s.getMem 0xfea4c8#64 = high regular := hm.b
  have h10 : s.getMem 0xfea4d0#64 = packed false := hm.c
  have ev : (s.getReg .x12).ult (s.getMem 0xfea4c8#64 +
      (if (s.getReg .x11).ult (s.getMem 0xfea4c0#64) = true then (1:Word) else 0)) = !tailRank i := by
    rw [h6,h7,h11,h12]; exact dispatch i hi
  have pq : q.pc = (if tailRank i then p + BitVec.ofNat 64 (4*10) else p + BitVec.ofNat 64 (4*13)) := by
    have e := br_pc (b:=p) (off:=8#64) (x:=4140#64) (y:=4128#64)
      (dx:=52#64) (dy:=40#64) ev (by decide) (by decide)
    cases ht : tailRank i <;> rw [ht] at e <;> exact e
  have rq : RegsPreserved [.x5,.x6,.x7,.x10,.x28] s q := SymState.regsPreserved rfl s _
  have mq : ∀ a, q.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have q5 : q.getReg .x5 = 0xfea4c0#64 := rfl
  have q6 : q.getReg .x6 = low regular := h6
  have q7 : q.getReg .x7 = adjusted i := by
    change s.getMem 0xfea4c8#64 + (if (s.getReg .x11).ult (s.getMem 0xfea4c0#64) = true then (1:Word) else 0) = _
    rw [h6,h7,h11]; rfl
  have q10 : q.getReg .x10 = packed false := h10
  have q11 : q.getReg .x11 = low i := (rq .x11 (by decide)).trans h11
  have q12 : q.getReg .x12 = high i := (rq .x12 (by decide)).trans h12
  cases hu : tailRank i with
  | false =>
    rw [hu, if_neg (by decide)] at pq
    rw [show localRank i = i by rw [localRank,if_neg (by rw [hu]; decide)]]
    exact ⟨q,8,by decide,h,pq,q10,q11,q12,rq.mono (by decide),mq⟩
  | true =>
    rw [hu, if_pos rfl] at pq
    have ha := symRun_reloc dx27Adjs dx27Adji (entry27_sub hc 10 3 (by decide)) q pq
      (by simp only [Result.obligs,dx27Adjs.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,q5]; decide +kernel)
    let t := dx27Adjs.res.st.toState q (dx27Adjs.res.pc.eval q + (p + BitVec.ofNat 64 (4*10) - 0x1000#64))
    have rt : RegsPreserved [.x10,.x11,.x12] q t := SymState.regsPreserved rfl q _
    have mt : ∀ a, t.getMem a = q.getMem a := SymState.memEq_of_nil rfl q _
    refine ⟨t,11,by decide,h.trans ha,bv_reloc_off p _ _ _ (by simp [dx27Adjs.res,E.eval]),?_,?_,?_,
      rq.trans rt (by decide) (by decide),fun a => (mt a).trans (mq a)⟩
    · change q.getMem (q.getReg .x5 + 24#64) = _
      rw [q5, mq]; exact hm.d
    · change q.getReg .x11 - q.getReg .x6 = _
      rw [q11, q6]; exact (subtract i hi hu).1
    · change q.getReg .x12 - q.getReg .x7 = _
      rw [q12, q7]; exact (subtract i hi hu).2
private theorem rot27_loop (rem : Nat) (hrem : rem ≤ 8) :
    ∀ {k : Nat} (hk : k + rem = 8) (s : MachineState),
      s.pc = p + BitVec.ofNat 64 (4*19) →
      s.getReg .x5 = BitVec.ofNat 64 (0x12c0 + 8*k) →
      s.getReg .x13 = 0x1300#64 →
      ∃ t, Steps image s (4 * rem) (4 * rem) t ∧
        t.pc = (if rem = 0 then p + BitVec.ofNat 64 (4*19) else p + BitVec.ofNat 64 (4*23)) ∧
        t.getReg .x5 = BitVec.ofNat 64 (0x12c0 + 8*(k + rem)) ∧
        RegsPreserved [.x5,.x7] s t ∧
        (∀ a : Word, (a.toNat < 0x12c0 + 8*k ∨ 0x12c0 + 8*(k + rem) ≤ a.toNat) → t.getMem a = s.getMem a) ∧
        (∀ j, k ≤ j → j < k + rem →
          t.getMem (BitVec.ofNat 64 (0x12c0 + 8*j)) = s.getMem (BitVec.ofNat 64 (0x12c0 + 8*(j + 1)))) := by
  induction rem with
  | zero =>
    intro k hk s hpc h5 _
    exact ⟨s, Steps.refl _, by simpa using hpc, by simpa using h5,
      fun _ _ => rfl, fun _ _ => rfl, fun j h1 h2 => by omega⟩
  | succ r ih =>
    intro k hk s hpc h5 h13
    have hk8 : k < 8 := by omega
    have hstep := symRun_reloc dx27RotSteps dx27RotStepi (entry27_sub hc 19 4 (by decide)) s hpc (by
      simp only [Result.obligs,dx27RotSteps.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,h5,BitVec.add_zero]
      exact ⟨valid8 (by omega) (by unfold MEMORY_BYTES; omega), by
        rw [ofNat_add]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)⟩)
    let u := dx27RotSteps.res.st.toState s (dx27RotSteps.res.pc.eval s + (p + BitVec.ofNat 64 (4*19) - 0x1000#64))
    have hu5 : u.getReg .x5 = BitVec.ofNat 64 (0x12c0 + 8*(k + 1)) := by
      simp only [u, SymState.toState_getReg, dx27RotSteps.res, RegFile.get, E.eval, BinOp.eval, h5]
      rw [ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hupres : RegsPreserved [.x5,.x7] s u := SymState.regsPreserved rfl s _
    have hu13 : u.getReg .x13 = 0x1300#64 := (hupres .x13 (by decide)).trans h13
    have hupc : u.pc = if r = 0 then p + BitVec.ofNat 64 (4*23) else p + BitVec.ofNat 64 (4*19) := by
      simp only [u, SymState.toState_pc, dx27RotSteps.res, E.eval, BinOp.eval, CmpOp.eval, h5, h13]
      rw [ofNat_add, show 0x12c0 + 8 * k + 8 = 0x12c0 + 8 * (k + 1) by omega]
      by_cases hr0 : r = 0
      · have heq : BitVec.ofNat 64 (0x12c0 + 8 * (k + 1)) = 0x1300#64 := by
          rw [show 0x12c0 + 8 * (k + 1) = 0x1300 by omega]
        simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hr0]
        exact bv_reloc_off p _ _ _ rfl
      · have hne : (BitVec.ofNat 64 (0x12c0 + 8 * (k + 1)) != 0x1300#64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro hq
          have := congrArg BitVec.toNat hq
          rw [bv_ofNat_toNat_of_lt (by omega)] at this
          have : (0x1300#64 : Word).toNat = 0x1300 := by decide
          omega
        rw [hne, if_pos rfl, if_neg hr0]; exact bv_reloc_off p _ _ _ rfl
    have hum : ∀ a : Word, u.getMem a =
        if a = BitVec.ofNat 64 (0x12c0 + 8*k) then s.getMem (BitVec.ofNat 64 (0x12c0 + 8*(k + 1))) else s.getMem a := by
      intro a
      rw [SymState.toState_getMem]
      simp only [dx27RotSteps.res, memEval, Addr.eval, E.eval, BinOp.eval, h5, BitVec.add_zero]
      rw [ofNat_add, show 0x12c0 + 8 * k + 8 = 0x12c0 + 8 * (k + 1) by omega]
    cases r with
    | zero =>
      rw [if_pos rfl] at hupc
      refine ⟨u, hstep, by simpa using hupc, hu5, hupres, ?_, ?_⟩
      · intro a ha
        rw [hum a, if_neg]
        intro hq; subst hq
        have : (BitVec.ofNat 64 (0x12c0 + 8*k)).toNat = 0x12c0 + 8*k := bv_ofNat_toNat_of_lt (by omega)
        omega
      · intro j hj1 hj2
        have hjk : j = k := by omega
        subst hjk; rw [hum, if_pos rfl]
    | succ r' =>
      rw [if_neg (Nat.succ_ne_zero r')] at hupc
      obtain ⟨t, hrest, htpc, ht5, htpres, htm_out, htm_in⟩ := ih (by omega) (k := k + 1) (by omega) u hupc hu5 hu13
      rw [if_neg (Nat.succ_ne_zero r')] at htpc
      refine ⟨t, Steps.of_eq (hstep.trans hrest) (by dsimp only [dx27RotSteps.res]; omega) (by dsimp only [dx27RotSteps.res]; omega),
        by simpa using htpc,
        by rw [ht5]; exact congrArg (BitVec.ofNat 64) (by omega),
        fun reg hreg => (htpres reg hreg).trans (hupres reg hreg), ?_, ?_⟩
      · intro a ha
        rw [htm_out a (by omega), hum a, if_neg]
        intro hq; subst hq
        have : (BitVec.ofNat 64 (0x12c0 + 8*k)).toNat = 0x12c0 + 8*k := bv_ofNat_toNat_of_lt (by omega)
        omega
      · intro j hj1 hj2
        by_cases hjk : j = k
        · subst hjk
          rw [htm_out _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hum, if_pos rfl]
        · rw [htm_in j (by omega) (by omega), hum, if_neg]
          intro hq
          have := congrArg BitVec.toNat hq
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
          omega
theorem finish27_run (u : Bool) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 14))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (0x1260 + 8 * (11 + HT0.len u)))
    (h31 : s.getReg .x31 = 53#64) :
    ∃ t k, k ≤ 38 ∧ Steps image s k k t ∧ t.pc = p + BitVec.ofNat 64 (4 * 24) ∧
    Restore27 u s t := by
  have hc0 := symRun_reloc dx27Chks dx27Chki (entry27_sub hc 14 3 (by decide)) s hpc
    (by simp only [Result.obligs, dx27Chks.res, Oblig.all])
  let u0 := dx27Chks.res.st.toState s (dx27Chks.res.pc.eval s + (p + BitVec.ofNat 64 (4*14) - 0x1000#64))
  have hu0_p : RegsPreserved [.x7,.x13] s u0 := SymState.regsPreserved rfl s _
  have hu0_m : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu0_31 : u0.getReg .x31 = 53#64 := (hu0_p .x31 (by decide)).trans h31
  cases u with
  | true =>
    have h13' : s.getReg .x13 = 0x1300#64 := h13
    have hu0_13 : u0.getReg .x13 = 0x1300#64 := by
      simp only [u0, SymState.toState_getReg, dx27Chks.res, RegFile.get, E.eval, BinOp.eval, h13']; rfl
    have hu0_pc : u0.pc = p + BitVec.ofNat 64 (4*23) := by
      simp only [u0, SymState.toState_pc, dx27Chks.res, E.eval, BinOp.eval, CmpOp.eval, h13']
      exact bv_reloc_off p _ _ _ (by decide)
    have hs1 := symRun_reloc dx27Stores dx27Storei (entry27_sub hc 23 1 (by decide)) u0 hu0_pc (by
      simp only [Result.obligs, dx27Stores.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu0_13, BitVec.add_zero]; decide)
    let t := dx27Stores.res.st.toState u0 (dx27Stores.res.pc.eval u0 + (p + BitVec.ofNat 64 (4*23) - 0x1000#64))
    have ht_p : RegsPreserved [] u0 t := SymState.regsPreserved rfl u0 _
    have ht_m : ∀ a : Word, t.getMem a = if a = 0x1300#64 then 53#64 else s.getMem a := fun a => by
      rw [SymState.toState_getMem]
      simp only [dx27Stores.res, memEval, Addr.eval, E.eval, hu0_13, hu0_31, BitVec.add_zero, hu0_m]
    refine ⟨t, 4, by decide, hc0.trans hs1, bv_reloc_off p _ _ _ (by simp [dx27Stores.res, E.eval]),
      (hu0_p.trans ht_p (by decide) (by decide)), ?_, ?_⟩
    · intro a ha
      have hn := ha _ List.mem_cons_self; simp only at hn
      have hne : a ≠ 0x1300#64 := by rintro rfl; exact absurd hn (by decide)
      rw [ht_m a, if_neg hne]
    · intro c hc'
      rw [ht_m]
      interval_cases c <;> rfl
  | false =>
    have h13' : s.getReg .x13 = 0x1308#64 := h13
    have hu0_13 : u0.getReg .x13 = 0x1300#64 := by
      simp only [u0, SymState.toState_getReg, dx27Chks.res, RegFile.get, E.eval, BinOp.eval, h13']; rfl
    have hu0_pc : u0.pc = p + BitVec.ofNat 64 (4*17) := by
      simp only [u0, SymState.toState_pc, dx27Chks.res, E.eval, BinOp.eval, CmpOp.eval, h13']
      exact bv_reloc_off p _ _ _ (by decide)
    have hi := symRun_reloc dx27RotInits dx27RotIniti (entry27_sub hc 17 2 (by decide)) u0 hu0_pc (by
      simp only [Result.obligs, dx27RotInits.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hu0_13, BitVec.add_zero]; decide)
    let u1 := dx27RotInits.res.st.toState u0 (dx27RotInits.res.pc.eval u0 + (p + BitVec.ofNat 64 (4*17) - 0x1000#64))
    have hu1_pc : u1.pc = p + BitVec.ofNat 64 (4*19) := bv_reloc_off p _ _ _ (by simp [dx27RotInits.res, E.eval])
    have hu1_p : RegsPreserved [.x5,.x31] u0 u1 := SymState.regsPreserved rfl u0 _
    have hu1_m : ∀ a, u1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u0 _ a).trans (hu0_m a)
    have hu1_5 : u1.getReg .x5 = BitVec.ofNat 64 (0x12c0 + 8*0) := by
      simp only [u1, SymState.toState_getReg, dx27RotInits.res, RegFile.get, E.eval, BinOp.eval, hu0_13]; rfl
    have hu1_13 : u1.getReg .x13 = 0x1300#64 := (hu1_p .x13 (by decide)).trans hu0_13
    have hu1_31 : u1.getReg .x31 = s.getMem 0x12c0#64 := by
      simp only [u1, SymState.toState_getReg, dx27RotInits.res, RegFile.get, E.eval, BinOp.eval, hu0_13, BitVec.add_zero, hu0_m]; rfl
    obtain ⟨u2, hlp, hu2_pc, _, hu2_p, hu2_out, hu2_in⟩ := rot27_loop hc 8 le_rfl (k := 0) rfl u1 hu1_pc hu1_5 hu1_13
    rw [if_neg (by decide)] at hu2_pc
    have hu2_13 : u2.getReg .x13 = 0x1300#64 := (hu2_p .x13 (by decide)).trans hu1_13
    have hu2_31 : u2.getReg .x31 = s.getMem 0x12c0#64 := (hu2_p .x31 (by decide)).trans hu1_31
    have hs1 := symRun_reloc dx27Stores dx27Storei (entry27_sub hc 23 1 (by decide)) u2 hu2_pc (by
      simp only [Result.obligs, dx27Stores.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_13, BitVec.add_zero]; decide)
    let t := dx27Stores.res.st.toState u2 (dx27Stores.res.pc.eval u2 + (p + BitVec.ofNat 64 (4*23) - 0x1000#64))
    have ht_p : RegsPreserved [] u2 t := SymState.regsPreserved rfl u2 _
    have ht_m : ∀ a : Word, t.getMem a = if a = 0x1300#64 then s.getMem 0x12c0#64 else u2.getMem a := fun a => by
      rw [SymState.toState_getMem]
      simp only [dx27Stores.res, memEval, Addr.eval, E.eval, hu2_13, hu2_31, BitVec.add_zero]
    refine ⟨t, 38, by decide, Steps.of_eq (((hc0.trans hi).trans hlp).trans hs1) (by dsimp only [dx27Chks.res, dx27RotInits.res, dx27Stores.res]) (by dsimp only [dx27Chks.res, dx27RotInits.res, dx27Stores.res]),
      bv_reloc_off p _ _ _ (by simp [dx27Stores.res, E.eval]),
      (((hu0_p.trans hu1_p (by decide) (by decide)).trans hu2_p (fun _ h => h) (by decide)).trans ht_p (fun _ h => h) (by decide)),
      ?_, ?_⟩
    · intro a ha
      have hn := ha _ List.mem_cons_self; simp only at hn
      have hne : a ≠ 0x1300#64 := by rintro rfl; exact absurd hn (by decide)
      rw [ht_m a, if_neg hne, hu2_out a (by omega), hu1_m a]
    · intro c hc'
      rw [ht_m]
      interval_cases c
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide), hu2_out _ (by decide), hu1_m]; rfl
      · rw [if_neg (by decide)]; exact (hu2_in 0 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 1 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 2 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 3 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 4 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 5 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 6 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_neg (by decide)]; exact (hu2_in 7 (by decide) (by decide)).trans (hu1_m _)
      · rw [if_pos rfl]; rfl
theorem pop27_run (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4*24))
    (S : Nat) (h2 : s.getReg .x2 = BitVec.ofNat 64 S)
    (hS : S % 8 = 0) (hS' : S+16 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 3 3 t ∧ t.pc = s.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 ∧
      t.getReg .x2 = BitVec.ofNat 64 (S+16) ∧ RegsPreserved [.x1,.x2] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc dx27Pops dx27Popi (entry27_sub hc 24 2 (by decide)) s hpc
    (by simp only [Result.obligs,dx27Pops.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BitVec.add_zero,h2]
        exact valid8 (by omega) (by omega))
  have h' := Steps.of_ret hc 26 (by simp [entry27With, entry27]) (dx27Pops.res.st.toState s
    (dx27Pops.res.pc.eval s + (p + BitVec.ofNat 64 (4*24) - 0x1000#64)))
    (bv_reloc_off p _ _ _ (by simp [dx27Pops.res,E.eval]))
  refine ⟨_, h.trans h', ?_, ?_, ?_, fun a => (MachineState.getMem_setPC).trans (SymState.memEq_of_nil rfl s _ a)⟩
  · simp only [MachineState.setPC, SymState.toState_getReg, dx27Pops.res, RegFile.get, E.eval, h2, BitVec.add_zero]
  · rw [MachineState.getReg_setPC]
    change s.getReg .x2 + 16#64 = _
    rw [h2, ofNat_add]
  · intro r hr
    exact MachineState.getReg_setPC.trans (SymState.regsPreserved (st:=dx27Pops.res.st) rfl s _ r hr)
end

end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- 2026-12-18, Kasimir. Execute the complete clipped HT0 decoder.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
theorem decoded {image : Image} {b : Word}
    (hW : At image b) (hc : CodeAt image (entryPC b) entry)
    (s : MachineState) (hpc : s.pc = entryPC b)
    (i : Nat) (hi : i < N_HTX 0)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hmeta : Survive.DataAt metadata metaBase s) (hdata : Survive.DataAt block base s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k cyc, k ≤ 10860 ∧ cyc ≤ 13649 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(0x1260,0x1308), stk s 64] ∧ WDigs t (HT0.digits i) 21 := by
  have hcW : CodeAt image (entryPC b) (entryWith 0xee9ff0ef#32 0xed1ff0ef#32) := by rwa [entryWith_default]
  obtain ⟨s0,S,hS,e0,p0,a2,r0,m0,saved⟩ := push_run hcW s hpc hsp
  obtain ⟨halign,hs,hm⟩ := hsp
  have keep (d : List Byte) (z : Nat) (hz : metaBase ≤ z) (hd : z + d.length ≤ 2^24)
      (loaded : Survive.DataAt d z s) : Survive.DataAt d z s0 := by
    intro j hj
    rw [m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq,bv_ofNat_toNat_of_lt (by omega)]
      simp only; omega)]
    exact loaded _ hj
  have hparams := meta_ok (keep _ _ le_rfl (by rw [metadata_len]; decide) hmeta)
  have blk := keep _ _ (by decide : metaBase ≤ base) (by rw [block_len]; decide) hdata
  obtain ⟨s1,k1,hk1,e1,p1,t10,t11,t12,r1,m1⟩ := select_run hcW s0 p0 i hi hparams
    ((r0 _ (by decide)).trans h11) ((r0 _ (by decide)).trans h12)
  obtain ⟨s2,e2,p2,u1,r2,m2⟩ := invoke hc _ s1 p1
  have u2 : s2.getReg .x2 = BitVec.ofNat 64 S := by
    rw [r2 .x2 (by decide), r1 .x2 (by decide), a2]
  have sp2 : (s2.getReg .x2).toNat = S := by
    rw [u2,bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]
  have ds : Survive.DataAt block base s2 := by
    intro j hj
    rw [m2,m1]
    exact blk j hj
  obtain ⟨s3,k3,c3,hk3,hc3,e3,⟨p3,r3,m3⟩,hd3⟩ := unrank_run hW s2 p2 (tailRank i)
    (localRank i) (local_valid i hi) (by exact le_trans (show (s2.getReg .x2).toNat ≤ metaBase by omega) (by decide))
    (table_of_bytes ds _) (table_of_bytes ds _)
    (by unfold StackOK; rw [sp2]; omega)
    ((r2 _ (by decide)).trans t10) ((r2 _ (by decide)).trans t11) ((r2 _ (by decide)).trans t12)
  rw [u1, bv_ret_align hc] at p3
  obtain ⟨s4,k4,hk4,e4,p4,h4⟩ := finish_run hcW (tailRank i) s3 p3
  have hd4 := restored i hi h4 hd3
  obtain ⟨r4,m4,-⟩ := h4
  have h2 : s4.getReg .x2 = BitVec.ofNat 64 S := by
    rw [r4 .x2 (by decide), r3 .x2 (by decide), u2]
  obtain ⟨s5,e5,p5,v2,r5,m5⟩ := pop_run hcW s4 p4 S h2 (by omega) (by omega)
  have hg := (dims (tailRank i)).2.2.2.2
  have frame (a : Word) (ha : a.toNat < 0x1260 ∨ 0x1308 ≤ a.toNat)
      (hb : a.toNat < S-48 ∨ S ≤ a.toNat) :
      s4.getMem a = s0.getMem a := by
    rw [m4 _ (fun q hq => by rw [List.mem_singleton.1 hq]; exact ha),
        m3 _ (fun q hq => by
          rcases List.mem_cons.1 hq with rfl|hq
          · simp only; omega
          · rw [List.mem_singleton.1 hq]; simp only [stk,sp2]; exact hb),m2,m1]
  refine ⟨s5,_,_,?_,?_,((((e0.trans e1).trans e2).trans e3).trans e4).trans e5,
      ⟨?_,fun a ha => ?_,fun a ha => ?_⟩,fun j hj => ?_⟩
  · omega
  · omega
  · rw [p5,frame _ (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hm; omega)]; omega),saved]
  · by_cases h : a = .x2
    · rw [h,v2,← hS]
      exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt (s.getReg .x2).isLt)
    have n : a ≠ .x1 := by rintro rfl; exact ha (by decide)
    have na : a ∉ [.x5,.x6,.x7] := fun e => ha (by simp [callerClob] at e ⊢; tauto)
    have nb : a ∉ preClob := fun e => ha (by simp [callerClob,preClob] at e ⊢; tauto)
    rw [r5 a (by simp [h,n]),r4 a na,r3 a ha,r2 a (by simp [n]), r1 a nb,r0 a (by simp [h])]
  · have out := ha _ List.mem_cons_self
    have st := ha (stk s 64) (by simp)
    simp only [stk,hS] at st
    rw [m5,frame _ out (by omega),m0 _ (fun q hq => by
      rw [List.mem_singleton.1 hq]; simp only; omega)]
  · rw [m5]; exact hd4 j hj
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- 2026-12-18, Kasimir. Concrete layer-zero decoder image and memory slices.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
open Survive (DataAt halfCode)
def routines : List (BitVec 32) :=
  CODE_divmod_128_64 ++ List.replicate 207 19 ++ halfCode ++ core ++ entry
def tables := metadata ++ block
theorem lengths : routines.length = 356 ∧ tables.length = 32936 ∧
    metaBase + tables.length = 0xff2568 := by
  rw [tables,List.length_append,metadata_len,block_len]
  decide +kernel
theorem linked {image : Image} {b : Word} (h : CodeAt image b routines) :
    At image b ∧ CodeAt image (entryPC b) entry := by
  have slice (i n : Nat) (hn : i+n ≤ 356) :=
    CodeAt.sub h i n (by rw [lengths.1]; exact hn)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · have e := slice 0 18 (by decide)
    rwa [show (routines.drop 0).take 18 = CODE_divmod_128_64 by decide +kernel,
      show b + BitVec.ofNat 64 (4*0) = b from BitVec.add_zero b] at e
  · have e := slice 267 58 (by decide)
    rw [show (routines.drop 267).take 58 = core by decide +kernel] at e
    exact e
  · have e := slice 225 42 (by decide)
    rw [show (routines.drop 225).take 42 = halfCode by decide +kernel] at e
    exact e
  · have e := slice 325 31 (by decide)
    rw [show (routines.drop 325).take 31 = entry by decide +kernel] at e
    exact e
theorem split_loaded {a b : List Byte} {s : MachineState} {z : Nat}
    (h : DataAt (a ++ b) z s) (ha : a.length % 8 = 0) :
    DataAt a z s ∧ DataAt b (z+a.length) s := by
  constructor
  · intro j hj
    have e := h j (by rw [List.length_append]; omega)
    rw [drop_take_left (by omega)] at e
    exact e
  · intro j hj
    have e := h (a.length / 8 + j) (by rw [List.length_append]; omega)
    rw [drop_take_right (by omega),
      show 8*(a.length/8+j)-a.length = 8*j by omega,
      show z+8*(a.length/8+j) = z+a.length+8*j by omega] at e
    exact e
theorem decode {image : Image} {b : Word} (h : CodeAt image b routines)
    (s : MachineState) (hpc : s.pc = entryPC b)
    (i : Nat) (hi : i < N_HTX 0)
    (hsp : StackOK s 64) (hlo : (s.getReg .x2).toNat ≤ metaBase)
    (hd : DataAt tables metaBase s)
    (h11 : s.getReg .x11 = low i) (h12 : s.getReg .x12 = high i) :
    ∃ t k cyc, k ≤ 10860 ∧ cyc ≤ 13649 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(0x1260,0x1308), stk s 64] ∧ WDigs t (HT0.digits i) 21 := by
  obtain ⟨hw,hc⟩ := linked h
  obtain ⟨ha,hb⟩ := split_loaded (a := metadata) (b := block) hd (by rw [metadata_len])
  rw [metadata_len] at hb
  exact decoded hw hc s hpc i hi hsp hlo ha hb h11 h12
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- 2026-12-18, Kasimir. Paired digest in the signer's target convention
-- and the verifier's carry convention. Based on the SkelCodec interface
-- of PiHiker and matejbester from PR 1008, 95b69c39d6fd.
namespace ShrincsGolfCandidate.S2769.PairedVerify
open ShrincsGolfCandidate.CodeW.Paired (Selection card_selection)
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
deriving instance DecidableEq for Item
instance : Inhabited Item := ⟨⟨default,default⟩⟩
def itemEquiv : Item ≃ HTPos × Selection where
  toFun g := (g.pos,g.c)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype Item := Fintype.ofEquiv _ itemEquiv.symm
theorem item_count :
    Fintype.card Item = Fintype.card HTPos * (2^70 * 255 * 2^102) := by
  rw [Fintype.card_congr itemEquiv,Fintype.card_prod,card_selection]
abbrev T : Nat := 98000
abbrev mult : Nat := 271184
def read (a : BitVec 256) : Option (Item × Nat) :=
  (CodeW.Paired.decode a).map fun x => (⟨x.1,x.2.1⟩,x.2.2.val)
def target (f : Nat → Nat) (a : BitVec 256) : Option Item :=
  match read a with
  | none => none
  | some (gd,t) => if t = f gd.pos.lf3.val then some gd else none
theorem target_eq (f : Nat → Nat) (a : BitVec 256) :
    target f a = CodeW.Paired.decodeTarget f a := by
  unfold target read CodeW.Paired.decodeTarget
  rcases CodeW.Paired.decode a with _|⟨p,c,t⟩ <;> rfl
theorem read_spec (g : Item) (t : Fin T) (a : BitVec 256) :
    read a = some (g,t.val) ↔ CodeW.Paired.dec a = some (g.pos,g.c,t) := by
  rw [read,CodeW.Paired.decode_eq]
  cases g
  rcases CodeW.Paired.dec a with _|⟨p,c,x⟩
  · simp
  simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,Item.mk.injEq,Fin.ext_iff,
    and_assoc]
theorem read_bound {g : Item} {t : Nat} {a : BitVec 256}
    (h : read a = some (g,t)) : t < T := by
  unfold read at h
  obtain ⟨⟨p,c,k⟩,_,e⟩ := Option.map_eq_some_iff.mp h
  have he : k.val = t := congrArg (fun y : Item × Nat => y.2) e
  rw [← he]
  exact k.isLt
theorem card_read (g : Item) {t : Nat} (ht : t < T) :
    (univ.filter fun a => read a = some (g,t)).card = g.pos.slot * mult := by
  unfold mult
  rw [← CodeW.Paired.count_exact g.pos g.c ⟨t,ht⟩]
  apply congrArg Finset.card
  exact filter_congr (fun a _ => read_spec g ⟨t,ht⟩ a)
theorem target_spec (f : Nat → Nat) (a : BitVec 256) (g : Item) :
    target f a = some g ↔ read a = some (g,f g.pos.lf3.val) := by
  unfold target
  rcases read a with _|⟨x,t⟩
  · simp
  change (if t = f x.pos.lf3.val then some x else none) = some g ↔ _
  by_cases h : t = f x.pos.lf3.val
  · rw [if_pos h,Option.some.injEq,Option.some.injEq,Prod.mk.injEq]
    exact ⟨fun e => ⟨e,by rw [← e,h]⟩, And.left⟩
  · rw [if_neg h]
    simp only [reduceCtorEq,Option.some.injEq,Prod.mk.injEq,false_iff]
    rintro ⟨rfl,e⟩
    exact h e
theorem card_target (g : Item) (f : Nat → Nat) (ht : f g.pos.lf3.val < T) :
    (univ.filter fun a => target f a = some g).card = g.pos.slot * mult := by
  rw [← card_read g ht]
  apply congrArg Finset.card
  exact filter_congr (fun a _ => target_spec f a g)
theorem carry_unique {a : BitVec 256} {x y : Item} {c d : Nat}
    (h : read a = some (x,c)) (e : read a = some (y,d)) : x = y ∧ c = d :=
  Prod.mk.inj (Option.some.inj (h.symm.trans e))
end ShrincsGolfCandidate.S2769.PairedVerify
-- 2026-12-18, Kasimir. Compare the direct HT0 judge with the word-based
-- specification of SkelScheme.accU at PR 1008, 95b69c39d6fd.
namespace ShrincsGolfCandidate.S2769.HT0
open ShrincsGolfCandidate.S2769.PairedVerify (choose0)
open ShrincsGolfCandidate.S54F.Row.SelectorClip (r goodLimit thresholds)
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def accepted (ds : List Nat) : Bool :=
  decide (∃ i : Fin (N_HTX 0), digits i.val = ds ∧ pass i.val)
theorem accepted_iff (i : Nat) (hi : i < N_HTX 0) :
    accepted (digits i) = true ↔ pass i := by
  rw [accepted,decide_eq_true_eq]
  constructor
  · rintro ⟨j,e,h⟩
    rwa [inj j.isLt hi e] at h
  · exact fun h => ⟨⟨i,hi⟩,rfl,h⟩
theorem word_count :
    ((range (N_HTX 0)).filter fun i => accepted (digits i) = true).card = N_SKIP 0 := by
  have he : ((range (N_HTX 0)).filter pass).card = N_SKIP 0 := count_skip
  refine Eq.trans ?_ he
  exact congrArg Finset.card (filter_congr fun i hi => accepted_iff i (mem_range.mp hi))
def checked (t : Nat) (a : BitVec 256) : Option (List Nat) :=
  match check a with
  | none => none
  | some (ds,c) => if c = t then some ds else none
theorem checked_iff (t : Nat) (a : BitVec 256) (ds : List Nat) :
    checked t a = some ds ↔ check a = some (ds,t) := by
  unfold checked
  rcases check a with _|⟨v,c⟩
  · simp
  by_cases e : c = t
  · simp [e]
  · simp [e]
theorem checked_eq (t : Nat) (a : BitVec 256) :
    checked t a = if inRange a ∧ carry a = t then some (digits (rank a)) else none := by
  unfold checked check
  by_cases e : inRange a <;> simp [e]
theorem offer_words (t : Nat) (a : BitVec 256) :
    offer t a = (checked t a).map fun ds => (ds,accepted ds) := by
  rw [checked_eq,offer]
  split
  · rw [Option.map_some]
    have h : accepted (digits (rank a)) = decide (pass (rank a)) :=
      Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact accepted_iff _ (Nat.mod_lt _ (by decide)))
    rw [h]
  · rfl
private theorem map_test {α : Type} (f : α → Bool) (x : Option α) :
    (x.map (fun v => (v,f v))).any Prod.snd = x.any f ∧
    (x.map (fun v => (v,f v))).any (fun y => !y.2) = x.any (fun v => !f v) := by
  cases x <;> exact ⟨rfl,rfl⟩
theorem judge_word (t : Nat) (a : BitVec 256) :
    (choose0 t).ok a = (checked t a).any accepted ∧
    (choose0 t).bad a = (checked t a).any (fun ds => !accepted ds) := by
  change (offer t a).any Prod.snd = _ ∧ (offer t a).any (fun x => !x.2) = _
  rw [offer_words]
  exact map_test accepted (checked t a)
theorem good_eq (t : Nat) (a : BitVec 256) :
    (choose0 t).ok a = true ↔ inRange a ∧ carry a = t ∧ pass (rank a) := by
  rw [← accept_iff]
  change ((offer t a).any Prod.snd = true) ↔ _
  rcases offer t a with _|⟨ds,b⟩
  · simp
  · cases b <;> simp
theorem exclusive (t : Nat) (a : BitVec 256) :
    ¬ ((choose0 t).ok a = true ∧ (choose0 t).bad a = true) := by
  rw [good_eq,PairedVerify.skip0]
  exact fun h => h.2.2.2 h.1.2.2
theorem good_count (t : Nat) (ht : t < htCarryT 0) :
    (univ.filter fun a => (choose0 t).ok a = true).card =
      K_HIT_144 * N_SKIP 0 * 2^112 := by
  rw [← count_accept t ht]
  exact congrArg Finset.card (filter_congr fun a _ => (good_eq t a).trans (accept_iff a t).symm)
theorem bad_count (t : Nat) (ht : t < htCarryT 0) :
    (univ.filter fun a => (choose0 t).bad a = true).card =
      K_HIT_144 * (N_HTX 0 - N_SKIP 0) * 2^112 := by
  have he : ((range (N_HTX 0)).filter pass).card = N_SKIP 0 := count_skip
  have hn := card_filter_add_card_filter_not (s := range (N_HTX 0)) pass
  rw [he,card_range] at hn
  have hn' : ((range (N_HTX 0)).filter fun i => ¬ pass i).card = N_HTX 0 - N_SKIP 0 := by omega
  rw [← hn', ← S2795.Budgets.SignV.card_low_carry (Bud.carry_room 0 (by decide)) ht
    (fun i => ¬pass i)]
  exact congrArg Finset.card (filter_congr fun a _ => PairedVerify.skip0 t a)
end ShrincsGolfCandidate.S2769.HT0
-- 2026-12-18, Kasimir. Paired FTS paths and complete assembly.
-- Adapted from SkelCorrOut in PR 1008, 95b69c39d6fd
-- (PiHiker from matejbester #974). Abstract the HT chain openings
namespace ShrincsGolfCandidate.S2769.PairedVerify
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2769.Bind (lvls sibOf leafAt_lt)
open ShrincsGolfCandidate.S2769.Bind2 (lvls_len laySlot_four)
open Corr
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
structure Emitted (h : Hash) (seed : BitVec 128) (p : HTPos) (l : Nat)
    (o : LayerOut) (q : VT × VT) : Prop where
  ctr : o.ctr < htMaxCtr l
  length : o.chains.length = htL l
  inside : ∀ x ∈ o.chains, InChain x
  pair : PairGood h (htCtx l (htTree l p.nat) (nodesL h seed l (htTree l p.nat))) (htShape l) (htHeight l) q
  path : o.path = (authPath l (p.leafAt l) q).1
  nonce : o.nonce = (authPath l (p.leafAt l) q).2
  top : l ≠ 3 → o.top = nodesOf q
theorem emit_of_made {h : Hash} {seed : BitVec 128} {p : HTPos}
    {l : Nat} {msg : Node × Node} {o : LayerOut} {ds : List Nat} {q : VT × VT}
    (m : Made h seed p l msg o ds q) : Emitted h seed p l o q := by
  refine ⟨m.ctr, by rw [m.chains,opened,List.length_map,List.length_range],?_,
    m.pair,m.path,m.nonce,m.top⟩
  intro x hx
  rw [m.chains] at hx
  obtain ⟨c,-,rfl⟩ := List.mem_map.mp hx
  exact cval_in h seed _ _ _ _ _
section
variable {h : Hash} {seed : BitVec 128} {gd : Item} (r : MRVal) {f : FtsOut} {q : VT × VT} (hf : FMade h seed gd f q) {o : Nat → LayerOut} {w : Nat → VT × VT} (hm : ∀ l < 4, Emitted h seed gd.pos l (o l) (w l))
include hm
theorem path_len {l : Nat} (hl : l < 4) : (o l).path.length = lvls l (gd.pos.leafAt l) + 2 := by
  rw [(hm l hl).path]; exact (path_fwd h hl (leafAt_lt _ l hl) (hm l hl).pair).1
theorem path_in {l : Nat} (hl : l < 4) : ∀ x ∈ (o l).path, InMerkle x := by
  intro x hx
  rw [(hm l hl).path] at hx
  exact (path_fwd h hl (leafAt_lt _ l hl) (hm l hl).pair).2.2.1 x hx
theorem path_head_in {l : Nat} (hl : l < 4) : InLeaf l ((o l).path.getD 0 0) := by
  exact inLeaf_of_single rfl (getD_in (by decide) (path_in hm hl) _)
theorem blk_len {l : Nat} (hl : l < 4) : (blk o l).length = layLen gd.pos l := by
  have e := path_len hm hl
  unfold blk layLen
  rw [lvls_len]
  split_ifs with h3
  · subst h3; rw [List.length_dropLast, List.length_drop, e]; omega
  · rw [List.length_drop, e]; omega
theorem blk_getD {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (blk o l).getD j 0 = (o l).path.getD (j + 1) 0 := by
  have e := blk_len hm hl
  have e2 : (blk o l).getD j 0 = ((o l).path.drop 1).getD j 0 := by
    unfold blk at e ⊢
    split_ifs at e ⊢ with h3
    · subst h3
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast, List.getD_eq_getElem]
    · rfl
  rw [e2]; simp [List.getD_eq_getElem?_getD]
include hf
theorem sent_lay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (sentNodes f o).getD (laySlot gd.pos l + j) 0 = (o l).path.getD (j + 1) 0 := by
  rw [sent_eq, block_getD 0 _ (blk o) (laySlot gd.pos) (layLen gd.pos) (fpath_spec h hf).1 (fun _ _ => rfl) (fun l hl => blk_len hm hl) hl hj, blk_getD hm hl hj]
omit hm in
theorem sent_fts {j : Nat} (hj : j < gd.pos.uLog) : (sentNodes f o).getD j 0 = f.path.getD j 0 := by
  rw [sent_eq]; simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [(fpath_spec h hf).1]; exact hj)
omit hf in
theorem top_last : (o 3).path.getLastD 0 = (o 3).path.getD (lvls 3 (gd.pos.leafAt 3) + 1) 0 := by
  have e := path_len hm (l := 3) (by decide)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, e, List.getD_eq_getElem?_getD]; rfl
omit hf in
theorem top_in : InMerkle ((o 3).path.getLastD 0) := by
  rw [top_last hm]; exact getD_in (by decide) (path_in hm (by decide)) _
omit hm in
theorem edges_len : f.edges.length = 46 := by
  obtain ⟨a,b,c,_,_,_,he⟩ := (fpath_spec h hf).2.2.2.1
  rw [he, List.length_append, rounds_length h seed gd 15 le_rfl]; rfl
theorem chain_lay {l : Nat} (hl : l < 4) {c : Nat} (hc : c < htL l) : (mkSig r gd.pos f o).chainLike (1 + htChainOff l + c) = (o l).chains.getD c 0 := by
  have hoff : ∀ l < 4, htChainOff l + htL l ≤ N_CHAINS := by decide
  have hn : htChainOff l + c < N_CHAINS := lt_of_lt_of_le (Nat.add_lt_add_left hc _) (hoff l hl)
  have hlen : ∀ l < 4, (o l).chains.length = htL l := fun l hl => (hm l hl).length
  have e := block_getD 0 f.edges (fun l => (o l).chains) htChainOff htL (edges_len hf) (fun _ _ => rfl) hlen hl hc
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [show 1 + htChainOff l + c - 1 = htChainOff l + c by omega]
  exact e
theorem sib_lay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) (cur : Node) (ha : agree (layMod l (gd.pos.leafAt l) (j + 1)) cur ((o l).path.getD (j + 1) 0) = true) :
    sibAt gd.pos (mkSig r gd.pos f o) (laySlot gd.pos l + j) cur = (o l).path.getD (j + 1) 0 := by
  rw [← slotMod_lay gd.pos hl hj, ← sent_lay hf hm hl hj] at ha
  rw [← sent_lay hf hm hl hj]
  exact sibAt_fwd (out_hi r gd.pos f o) (out_stream r gd.pos f o) (slot_lt _ hl hj) cur ha
theorem out_sent (pkSum : Nat) {l : Nat} (hl : l < 4) : Sent gd.pos (mkSig r gd.pos f o) pkSum (((o 3).path.getLastD 0).toNat / 2 ^ mBit 3 1 / PK_R) l (o l) where
  ctr := by rw [dif_pos hl]; rfl
  non := by
    unfold ParsedSig.non; rw [dif_pos (by omega)]
    exact if_pos hl
  rem := by unfold ParsedSig.carried; rw [dif_pos hl]; rfl
  chain := fun c hc => chain_lay r hf hm hl hc
  sib := fun j hj cur ha hsum => by
    unfold sibOf
    split_ifs with h3
    · obtain ⟨rfl, rfl⟩ := h3
      have hb : layMod 3 (gd.pos.leafAt 3) (lvls 3 (gd.pos.leafAt 3) + 1) = mMod 3 1 := by
        have e1 := lvls_len 3 (gd.pos.leafAt 3)
        have e2 : pathLen 3 (gd.pos.leafAt 3) = lvls 3 (gd.pos.leafAt 3) + 2 := by omega
        have e3 : 8 ≤ pathLen 3 (gd.pos.leafAt 3) := by have := Bind2.shallow_lt 3 (gd.pos.leafAt 3); unfold pathLen; rw [show htHeight 3 = 9 from rfl]; omega
        unfold layMod; rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
      rw [hb] at ha
      rw [top_last hm]; exact topJoin_fwd ha (hsum rfl rfl)
    · have hlt : j < layLen gd.pos l := by
        unfold layLen; rw [lvls_len]; split_ifs <;> omega
      exact sib_lay r hf hm hl hlt cur ha
omit hm in
theorem out_fts : evalWithAnswerFn h (verifyM books gd (mkSig r gd.pos f o)) = f.top := by
  refine (fpath_spec h hf).2.2.2.2 _ ?_ rfl (fun i hi => ?_) (fun j hj cur ha => ?_)
  · unfold ParsedSig.non; rw [dif_pos (by decide)]; rfl
  · have hn : i < N_CHAINS := hi.trans (by decide)
    unfold ParsedSig.chainLike
    rw [if_neg (by omega), dif_pos (by omega)]
    unfold mkSig
    dsimp only
    rw [Nat.add_sub_cancel_left]
    simp only [List.append_assoc]
    exact List.getD_append _ _ _ _ (by rw [edges_len hf]; exact hi)
  · rw [← slotMod_fts _ hj, ← sent_fts (o := o) hf hj] at ha
    rw [← sent_fts (o := o) hf hj]
    exact sibAt_fwd (out_hi r gd.pos f o) (out_stream r gd.pos f o) (fts_lt _ hj) cur ha
theorem out_encodable (hr : r.toNat < SALT_P) : Encodable (mkSig r gd.pos f o) := by
  have hR := rounds_in h seed gd 15 le_rfl []
  refine ⟨fun l => (hm l.val l.isLt).ctr, fun t => ?_, authTop_rem (top_in hm), fun l => ?_, ?_, fun i => ?_, fun j => ?_, hr⟩
  · change (if t.val < 4 then (o t.val).nonce else f.nonce) < _
    split_ifs with ht
    · rw [(hm _ ht).nonce]; exact (path_fwd h ht (leafAt_lt _ _ ht) (hm _ ht).pair).2.1
    · rw [show t.val = 4 by omega]; exact (fpath_spec h hf).2.1
  · exact auth0_rem l.isLt (path_head_in hm l.isLt)
  · change InStep1 f.guard; rw [hf.guard]; exact hR.1
  · refine getD_in zero_chain (fun x hx => ?_) _
    have hc : ∀ l < 4, ∀ x ∈ (o l).chains, InChain x := fun l hl => (hm l hl).inside
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · obtain ⟨a,b,c,ha,hb,hc,he⟩ := (fpath_spec h hf).2.2.2.1
      rw [he] at hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl) | hx
      · exact ha
      · exact hb
      · exact hc
      · exact hR.2 x hx
    · exact hc 0 (by decide) x hx
    · exact hc 1 (by decide) x hx
    · exact hc 2 (by decide) x hx
    · exact hc 3 (by decide) x hx
  · have hb : ∀ l < 4, ∀ x ∈ blk o l, InMerkle x := fun l hl x hx => by
      unfold blk at hx
      split_ifs at hx with h3
      · exact path_in hm (l := 3) (by decide) x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
      · exact path_in hm hl x (List.mem_of_mem_drop hx)
    have : InMerkle ((sentNodes f o).getD (slotBack gd.pos j.val) 0) := getD_in (by decide) (fun x hx => by
      rw [sent_eq] at hx
      simp only [List.mem_append] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · exact (fpath_spec h hf).2.2.1 x hx
      · exact hb 0 (by decide) x hx
      · exact hb 1 (by decide) x hx
      · exact hb 2 (by decide) x hx
      · exact hb 3 (by decide) x hx) _
    exact Bind2.highOf_lt gd.pos (sentNodes f o) j this
end
end ShrincsGolfCandidate.S2769.PairedVerify
-- 2026-12-18, Kasimir. Apply the uniform offer and refusal bounds
-- PR 1008, 95b69c39d6fd, PiHiker from matejbester PR 974).
namespace ShrincsGolfCandidate.S2769.HT0
open ShrincsGolfCandidate.S2769.PairedVerify (choose0)
open ShrincsGolfCandidate.S2795.BudF (Good Skip pr pr_bits pr_add_not)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_add qE_one)
open scoped ENNReal BigOperators
attribute [local instance 10] Classical.propDecidable
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
theorem good_word (t : Nat) (u : BitVec 256) :
    Good (checked t) accepted u ↔ (choose0 t).ok u = true := by
  rw [(judge_word t u).1,Option.any_eq_true]
  rfl
theorem skip_word (t : Nat) (u : BitVec 256) :
    Skip (checked t) accepted u ↔ (choose0 t).bad u = true := by
  rw [(judge_word t u).2,Option.any_eq_true]
  unfold Skip
  simp
theorem pr_good {t : Nat} (ht : t < htCarryT 0) :
    pr (Good (checked t) accepted) = qE (CapU.hit 0) := by
  have h := good_count t ht
  generalize hm : 2 ^ 112 = m at h
  refine pr_bits _ hm.symm (Eq.trans (congrArg Finset.card ?_) h)
  ext u
  simp only [Finset.mem_filter,good_word]
theorem pr_skip {t : Nat} (ht : t < htCarryT 0) :
    pr (Skip (checked t) accepted) =
      qE ((K_HIT_144 * (N_HTX 0 - N_SKIP 0) : Nat) / 2 ^ 144) := by
  have h := bad_count t ht
  generalize hm : 2 ^ 112 = m at h
  refine pr_bits _ hm.symm (Eq.trans (congrArg Finset.card ?_) h)
  ext u
  simp only [Finset.mem_filter,skip_word]
theorem pr_not_good {t : Nat} (ht : t < htCarryT 0) :
    pr (fun u => ¬ Good (checked t) accepted u) = qE (1 - CapU.hit 0) := by
  have h := pr_add_not (Good (checked t) accepted)
  rw [pr_good ht] at h
  have h1 : qE (CapU.hit 0) + qE (1 - CapU.hit 0) = 1 := by
    rw [← qE_add (CapU.hit_nn 0) (sub_nonneg.2 (CapU.hit_le (by decide))),add_sub_cancel,qE_one]
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans h1.symm)
noncomputable def refused (t n : Nat) : ℝ≥0∞ :=
  (1 + pr (Skip (checked t) accepted) * 48) ^ n / 48 ^ (SKIP_K + 1)
theorem refused_eq {t : Nat} (ht : t < htCarryT 0) (n : Nat) :
    refused t n = CapU.refused 0 t n := by
  rw [refused,CapU.refused,pr_skip ht,CapU.pr_skip (by decide : 0 < 4) ht]
theorem refused_le {t : Nat} (ht : t < htCarryT 0) :
    refused t (Match2769.CR 0 + 100) ≤ qE (1 / 2^76) := by
  rw [refused_eq ht]
  exact CapU.refused_le (by decide) ht
private theorem hit_arith (B : Nat) :
    ((B * 2^112 : Nat) : ℝ) / ((2^256 : Nat) : ℝ) =
      (((B : ℚ) / 2^144 : ℚ) : ℝ) := by
  push_cast
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring
theorem mean_acc {t : Nat} (ht : t < htCarryT 0) :
    (𝔼 u : BitVec 256, if (choose0 t).ok u then (1 : ℝ) else 0) = (CapU.hit 0 : ℝ) := by
  classical
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, good_count t ht,
    Fintype.card_bitVec,CapU.hit]
  exact hit_arith _
end ShrincsGolfCandidate.S2769.HT0
-- Adapted 2026-12-18 by Kasimir from SkelScheme, SkelCodec, Machine/Defs
-- and BudCount in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16
-- by PiHiker from matejbester PR 974, 92c84d219cf3.
namespace ShrincsGolfCandidate.S2769.PairedVerify
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme (wireHN htChainOff climbM pkChainM)
open ShrincsGolfCandidate.S2795.Wire (wireHWots wireHMsg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery order)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def row (l : Nat) := if l = 0 then S54F.Row.SelectorClip.r else S2769.Fold.row l
def FoldOK (l : Nat) (ds : List Nat) : Prop := (row l).Covers (fun c => ds.getD c 0)
instance (l : Nat) (ds : List Nat) : Decidable (FoldOK l ds) := by
  unfold FoldOK S54F.Row.Covers; infer_instance
def unrankWots (l i : Nat) := if l = 0 then HT0.digits i else S2769.unrankWots l i
def decodeHWots (l : Nat) (ans : BitVec 256) : Option (List Nat × Nat) :=
  let x := hWotsX ans
  if x < K_HIT_144 * htCarryT l * N_HTX l then some (unrankWots l (x % N_HTX l), x / N_HTX l % htCarryT l) else none
def authTopJoin (rem carry : Nat) : Option Nat :=
  let u := rem * T + carry
  if u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX then some u else none
def foldLeafM (l tree lf nonce : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec Node :=
  (row l).foldM (Scheme.Fold.address tree lf) nonce (fun c => ds.getD c 0) x
def verifyLayerM (p : HTPos) (sg : ParsedSig) (pkSum authTop l : Nat) (msg : Node × Node) : OracleComp HashSpec (Option ((Node × Node) × PublicKey)) := do
  let tree := htTree l p.nat
  let lf := p.leafAt l
  let a ← hQuery (wireHWots l tree lf (if h : l < 4 then sg.ctr ⟨l, h⟩ else 0) msg.1 msg.2)
  match decodeHWots l a with
  | none => pure none
  | some (ds, carry) =>
    if ¬ FoldOK l ds then pure none else
    match auth0Join l (sg.carried l) carry with
    | none => pure none
    | some auth0 => do
      let la ← foldLeafM l tree lf (sg.non l) ds (fun c => sg.chainLike (1 + htChainOff l + c))
      let s := shallow l lf
      let i := leafIdx l lf
      let q := order i la auth0
      let ans ← hQuery (wireHN l tree (i / 2) s 0 q.1 q.2)
      let n := pathLen l lf - 2
      let nd ← climbM (fun k i => wireHN l tree i k 0) (fun k => sibAt p sg (laySlot p l + (k - s - 1))) n (s + 1) (i / 2) (merkleNodeOf ans)
      let t := order (i / 2 ^ (n + 1)) nd (if l = 3 then topJoin pkSum authTop nd else sibAt p sg (laySlot p l + n) nd)
      if l = 3 then do
        let root ← pkChainM t
        pure (some ((0, 0), root))
      else pure (some (t, 0))
def verifyIdeal (pk : PublicKey) (msg : Message) (sig : Sig) : OracleComp HashSpec Bool := do
  match decodeSig sig with
  | none => pure false
  | some sg => do
    let a ← hQuery (wireHMsg (widen sg.r) msg)
    match read a with
    | none => pure false
    | some (gd, carry) => match authTopJoin sg.authTopRem carry with
      | none => pure false
      | some authTop =>
        if !padOK gd.pos sg then pure false
        else do
          let m0 ← verifyM books gd sg
          match ← verifyLayerM gd.pos sg (pkUnpackSum pk) authTop 0 m0 with
          | none => pure false
          | some (m1, _) => match ← verifyLayerM gd.pos sg (pkUnpackSum pk) authTop 1 m1 with
            | none => pure false
            | some (m2, _) => match ← verifyLayerM gd.pos sg (pkUnpackSum pk) authTop 2 m2 with
              | none => pure false
              | some (m3, _) => match ← verifyLayerM gd.pos sg (pkUnpackSum pk) authTop 3 m3 with
                | none => pure false
                | some (_, pk') => pure (pk' == pk)
def layersM (p : HTPos) (sg : ParsedSig) (pkSum authTop : Nat) : Nat → Nat → Node × Node → OracleComp HashSpec (Option PublicKey)
  | n, l, msg => do
    match ← verifyLayerM p sg pkSum authTop l msg with
    | none => pure none
    | some (m, pk) => match n with
      | 0 => pure (some pk)
      | n' + 1 => layersM p sg pkSum authTop n' (l + 1) m
def verifyParsedM (pk : PublicKey) (msg : Message) (sg : ParsedSig) : OracleComp HashSpec Bool := do
  let a ← hQuery (wireHMsg (widen sg.r) msg)
  match read a with
  | none => pure false
  | some (gd, carry) => match authTopJoin sg.authTopRem carry with
    | none => pure false
    | some authTop =>
      if !padOK gd.pos sg then pure false
      else do
        let m0 ← verifyM books gd sg
        let o ← layersM gd.pos sg (pkUnpackSum pk) authTop 3 0 m0
        pure (match o with | none => false | some k => k == pk)
theorem verifyIdeal_eq (pk : PublicKey) (msg : Message) (sig : Sig) :
    verifyIdeal pk msg sig = match decodeSig sig with | none => pure false | some sg => verifyParsedM pk msg sg := by
  unfold verifyIdeal verifyParsedM
  generalize decodeSig sig = decoded, read = digest, authTopJoin = join, pkUnpackSum pk = ps
  as_aux_lemma =>
    cases decoded with
    | none => rfl
    | some sg =>
      dsimp only
      refine bind_congr fun a => ?_
      rcases digest a with _ | ⟨gd, carry⟩
      · rfl
      simp only
      cases join sg.authTopRem carry with
      | none => rfl
      | some authTop =>
        simp only
        split_ifs
        · rfl
        refine bind_congr fun m0 => ?_
        simp only [layersM, bind_assoc]
        refine bind_congr fun x0 => ?_
        rcases x0 with _ | ⟨m1, r1⟩ <;> simp only [pure_bind, bind_assoc]
        refine bind_congr fun x1 => ?_
        rcases x1 with _ | ⟨m2, r2⟩ <;> simp only [pure_bind, bind_assoc]
        refine bind_congr fun x2 => ?_
        rcases x2 with _ | ⟨m3, r3⟩ <;> simp only [pure_bind, bind_assoc]
        refine bind_congr fun x3 => ?_
        rcases x3 with _ | ⟨m4, r4⟩ <;> simp only [pure_bind]
end ShrincsGolfCandidate.S2769.PairedVerify
-- Adapted 2026-12-18 by Kasimir from BudCount in Sikloon-btc PR 1008,
-- 95b69c39d6fd, modified 2026-12-16 by PiHiker from matejbester PR 974,
namespace ShrincsGolfCandidate.S2769.PairedVerify
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769.Bud (blocks_HN climb_cost cost_pkChainM)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Scheme.Counts (sum_getD)
open ShrincsGolfCandidate.S2795.Wire (blocks_wireHWots blocks_wireHMsg)
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def verifySteps (l : Nat) : Nat := if l = 0 then 448 else htV l
theorem decodeHWots_zero (a : BitVec 256) : decodeHWots 0 a = HT0.check a := rfl
theorem decodeHWots_tail {l : Nat} (hl : l ≠ 0) (a : BitVec 256) :
    decodeHWots l a = S2769.decodeHWots l a := by
  simp only [decodeHWots, S2769.decodeHWots, unrankWots, if_neg hl]
theorem decodeHWots_sum {l : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} {c : Nat}
    (e : decodeHWots l a = some (ds, c)) : ds.length = htL l ∧ ds.sum = verifySteps l := by
  by_cases z : l = 0
  · subst l
    rw [decodeHWots_zero] at e
    have H := HT0.check_ok a ds c e
    exact ⟨H.1, H.2.2.1⟩
  rw [decodeHWots_tail z] at e
  rw [verifySteps, if_neg z]
  exact Bud.decodeHWots_sum hl e
private theorem fold_walk_cost (h : Hash) (r : S54F.Row) (a : S54F.Address)
    (v : S54F.Table) (c n st : Nat) (x : Node) :
    compBlocks h (r.walkM a v c n st x) = n := by
  induction n generalizing st x with
  | zero => rfl
  | succ n ih =>
    have hq : (r.query a v c st x).blocks = 1 := by unfold S54F.Row.query; split <;> rfl
    rw [S54F.Row.walkM, compBlocks_bind, compBlocks_hQuery, hq,
      compBlocks_bind, ih, compBlocks_pure]
    omega
private theorem fold_run_cost (h : Hash) (r : S54F.Row) (a : S54F.Address) (d : S54F.Digits)
    (x : S54F.Sends) (n : Nat) :
    compBlocks h (r.runM a d x n) = ∑ c ∈ Finset.range n, d c := by
  induction n with
  | zero => rw [S54F.Row.runM, compBlocks_pure, Finset.sum_range_zero]
  | succ n ih =>
    rw [S54F.Row.runM, compBlocks_bind, ih, compBlocks_bind, fold_walk_cost, compBlocks_pure,
      Nat.add_zero, Finset.sum_range_succ]
private theorem fold_cost (h : Hash) (l tree lf nonce : Nat) (ds : List Nat) (x : Nat → Node)
    (hl : l < 4) (hd : ds.length = htL l ∧ ds.sum = verifySteps l) :
    compBlocks h (foldLeafM l tree lf nonce ds x) = verifySteps l + 1 := by
  have hs : (row l).size = htL l := by interval_cases l <;> rfl
  rw [foldLeafM, S54F.Row.foldM, compBlocks_bind, fold_run_cost, hs]
  simp only [S54F.Row.leafM, compBlocks_bind, compBlocks_hQuery, compBlocks_pure,
    show ∀ v, ((row l).finish (Scheme.Fold.address tree lf) nonce v).blocks = 1 from fun _ => rfl,
    Nat.add_zero]
  rw [sum_getD _ _ hd.1, hd.2]
def lyCost (l : Nat) : Nat := verifySteps l + htHeight l + 1 + dblN l + if l = 3 then 3 else 0
theorem cost_layer (h : Hash) (p : HTPos) (sg : ParsedSig) (pkSum authTop : Nat) {l : Nat} (hl : l < 4) (msg : Node × Node) :
    compBlocks h (verifyLayerM p sg pkSum authTop l msg) + shallow l (p.leafAt l) ≤ lyCost l := by
  have hs : shallow l (p.leafAt l) < 2 := by unfold shallow; split_ifs <;> omega
  have hH : 9 ≤ htHeight l := by interval_cases l <;> decide
  rw [verifyLayerM]
  simp only [compBlocks_bind, compBlocks_hQuery, blocks_wireHWots]
  generalize evalWithAnswerFn h (hQuery _) = a
  rcases e : decodeHWots l a with _ | ⟨ds, carry⟩
  · simp only [compBlocks_pure, lyCost]; omega
  have hd := decodeHWots_sum hl e
  dsimp only
  by_cases ok : FoldOK l ds
  swap
  · rw [if_pos ok]; simp only [compBlocks_pure, lyCost]; omega
  rw [if_neg (not_not.2 ok)]
  rcases auth0Join l (sg.carried l) carry with _ | auth0
  · simp only [compBlocks_pure, lyCost]; omega
  simp only [compBlocks_bind, fold_cost h _ _ _ _ ds _ hl hd, compBlocks_hQuery,
    lyCost, blocks_HN, climb_cost h (fun k i a b => blocks_HN l _ i k 0 a b), pathLen]
  by_cases c : l = 3
  · simp only [if_pos c, compBlocks_bind, compBlocks_pure, cost_pkChainM]
    omega
  · simp only [if_neg c, compBlocks_pure]
    omega
theorem layers_total : lyCost 0 + lyCost 1 + lyCost 2 + lyCost 3 = 1731 := by decide
private def allowance (p : HTPos) : Nat → Nat → Nat
  | 0, l => lyCost l - shallow l (p.leafAt l)
  | n+1, l => lyCost l - shallow l (p.leafAt l) + allowance p n (l+1)
private theorem layers_cost (h : Hash) (p : HTPos) (sg : ParsedSig) (ps t : Nat)
    (n l : Nat) (hl : n+l < 4) (m : Node × Node) :
    compBlocks h (layersM p sg ps t n l m) ≤ allowance p n l := by
  induction n generalizing l m with
  | zero =>
    have H := cost_layer h p sg ps t (l := l) (by omega) m
    rw [layersM, compBlocks_bind, allowance]
    rcases evalWithAnswerFn h (verifyLayerM p sg ps t l m) with _ | ⟨m', pk⟩ <;>
      simp only [compBlocks_pure] <;> omega
  | succ n ih =>
    have H := cost_layer h p sg ps t (l := l) (by omega) m
    rw [layersM, compBlocks_bind, allowance]
    rcases evalWithAnswerFn h (verifyLayerM p sg ps t l m) with _ | ⟨m', pk⟩
    · simp only [compBlocks_pure]; omega
    exact Nat.add_le_add (by omega) (ih (l+1) (by omega) m')
private theorem allowance_four (p : HTPos) : allowance p 3 0 + p.sh ≤ 1731 := by
  have H := layers_total
  have h1 : shallow 1 (p.leafAt 1) ≤ lyCost 1 := by
    have : 1 ≤ lyCost 1 := by decide
    unfold shallow
    split_ifs <;> omega
  have h3 : shallow 3 (p.leafAt 3) ≤ lyCost 3 := by
    have : 1 ≤ lyCost 3 := by decide
    unfold shallow
    split_ifs <;> omega
  change (lyCost 0 - shallow 0 (p.leafAt 0)) +
    ((lyCost 1 - shallow 1 (p.leafAt 1)) + ((lyCost 2 - shallow 2 (p.leafAt 2)) +
      (lyCost 3 - shallow 3 (p.leafAt 3)))) +
    (shallow 1 (p.leafAt 1) + shallow 3 (p.leafAt 3)) ≤ 1731
  omega
theorem verify_compression_allowance : 5024 * 2258 ≤ 4121 * 2753 := by decide
theorem compBlocks_verifyIdeal_le (h : Hash) (pk : PublicKey) (msg : Message) (sig : Sig) :
    compBlocks h (verifyIdeal pk msg sig) ≤ 2258 := by
  rw [verifyIdeal_eq]
  unfold verifyParsedM
  generalize decodeSig sig = decoded, read = digest, authTopJoin = join, books = B
  as_aux_lemma =>
    rcases decoded with _ | sg
    · simp only [compBlocks_pure]; omega
    simp only [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg]
    generalize evalWithAnswerFn h (hQuery _) = a
    rcases digest a with _ | ⟨gd, carry⟩
    · simp only [compBlocks_pure]; omega
    dsimp only
    rcases join sg.authTopRem carry with _ | authTop
    · simp only [compBlocks_pure]; omega
    dsimp only
    by_cases hpad : (!padOK gd.pos sg) = true
    · rw [if_pos hpad]; simp only [compBlocks_pure]; omega
    rw [if_neg hpad]
    simp only [compBlocks_bind, compBlocks_pure]
    have hf := verify_cost h B gd sg
    have hl := layers_cost h gd.pos sg (pkUnpackSum pk) authTop 3 0 (by decide)
      (evalWithAnswerFn h (verifyM B gd sg))
    have ha := allowance_four gd.pos
    omega
end ShrincsGolfCandidate.S2769.PairedVerify
-- Adapted 2026-12-18 by Kasimir from SkelCodec and Bind in Sikloon-btc
-- PR 1008, 95b69c39d6fd, modified 2026-12-16 by PiHiker from matejbester
-- PR 974, 92c84d219cf3.
namespace ShrincsGolfCandidate.S2769.PairedVerify
set_option maxRecDepth 8192
def WotsOK (l : Nat) (v : List Nat) : Prop :=
  v.length = (row l).size ∧ (row l).Valid (fun i => v.getD i 0)
theorem row_size {l : Nat} (hl : l < 4) : (row l).size = htL l := by
  interval_cases l <;> rfl
theorem row_layer {l : Nat} (hl : l < 4) : (row l).layer.val = l := by
  interval_cases l <;> rfl
theorem row_width {l : Nat} (hl : l < 4) (b : Nat) : (row l).width b ≤ htW l := by
  rw [S54F.Row.width, row_layer hl]
  exact Nat.sub_le _ _
theorem decode_spec {l : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} {c : Nat}
    (e : decodeHWots l a = some (ds,c)) : WotsOK l ds ∧ c < htCarryT l := by
  by_cases z : l = 0
  · subst l
    rw [decodeHWots_zero] at e
    have H := HT0.check_ok a ds c e
    exact ⟨⟨H.1, H.2.1⟩, H.2.2.2⟩
  rw [decodeHWots_tail z] at e
  simp only [WotsOK, row, if_neg z]
  exact Bind.decode_spec hl e
theorem decodeHWots_ok {l : Nat} (hl : l < 4) {a : BitVec 256} {ds : List Nat} {c : Nat}
    (e : decodeHWots l a = some (ds,c)) : WotsOK l ds := (decode_spec hl e).1
theorem digit_lt {l : Nat} (hl : l < 4) {ds : List Nat} (hd : WotsOK l ds)
    {b : Nat} (hb : b < htL l) : ds.getD b 0 < htW l :=
  (hd.2.1 b ((row_size hl).symm ▸ hb)).trans_le (row_width hl b)
end ShrincsGolfCandidate.S2769.PairedVerify
-- Adapted 2026-12-18 by Kasimir from SkelScheme, SparseCorrect and SparseEquiv
-- in Sikloon-btc PR 1008, 95b69c39d6fd, modified 2026-12-16 by
-- PiHiker from matejbester PR 974, 92c84d219cf3.
namespace ShrincsGolfCandidate.S2769.PairedVerify.NewRow
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (getD_map_range)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
open ShrincsGolfCandidate.S2795 (joinAns)
open ShrincsGolfCandidate.S2795.Red (eval_seqM_range)
open ShrincsGolfCandidate.S2769.Scheme (Active Selected LayerOut authPath nodesOf)
def calls (l : Nat) := if l = 0 then 154 else htCalls l
def count (l : Nat) := if l = 0 then 306 else htCoefs l
def coefsM (seed : BitVec 128) (l tree : Nat) : OracleComp HashSpec (List Nat) := do
  let as ← seqM (fun i => hQuery (wireHtCall l tree i seed)) (calls l) 0
  pure (coefsOf (count l) (joinAns as))
def saved (l : Nat) (v : S54F.Table) : Active :=
  (List.range (htL l)).map fun c => (List.range ((row l).width c)).map (v c)
def htLeafM (l tree lf : Nat) (coefs : List Nat) (save : Bool) :
    OracleComp HashSpec (List Node × Active) := do
  let r := row l
  let v ← r.runM (Scheme.Fold.address tree lf) r.top (startOf l coefs lf) r.size
  pure (r.roots v, if save then saved l v else [])
def htLeavesM (seed : BitVec 128) (l tree : Nat) (active : Option Nat) :
    OracleComp HashSpec (List (List Node) × Active) := do
  let co ← coefsM seed l tree
  let ls ← seqM (fun lf => htLeafM l tree lf co (active == some lf)) (htN l) 0
  pure (ls.map Prod.fst, ls.flatMap Prod.snd)
def openLayer (p : HTPos) (l : Nat) (win : Selected) (active : Active) (ds : List Nat) : LayerOut :=
  let path := authPath l (p.leafAt l) win.pair
  let ch := (List.range (htL l)).map fun i => (active.getD i []).getD ((row l).width i - 1 - ds.getD i 0) 0
  ⟨0, path.2, ch, path.1, nodesOf win.pair⟩
def cuts (l : Nat) : Nat := if l = 0 then 12 else htCut l
def width (l c : Nat) := htW l - if c < cuts l then 1 else 0
def htCoefM (seed : BitVec 128) (l : Fin 4) (tree : Fin (2^64)) := coefsM seed l tree
theorem htCoefM_eq (seed : BitVec 128) (l : Fin 4) (tree : Fin (2^64)) :
    htCoefM seed l tree = (do
      let as ← seqM (fun i => hQuery (Scheme.htCoefQuery l tree i seed)) (calls l) 0
      pure (coefsOf (count l) (joinAns as))) := rfl
theorem width_eq {l : Nat} (hl : l < 4) (i : Nat) : (row l).width i = width l i := by
  interval_cases l <;> rfl
end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
