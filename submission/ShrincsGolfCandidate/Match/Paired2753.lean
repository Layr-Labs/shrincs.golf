-- 2026-12-19, Kasimir. Use complete selector groups under the revised signing limit.
-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-18 by Kasimir. Use the paired 2,753-byte wire and matching carry.
-- Updated 2026-12-18 by Kasimir. The 366-word HT0 extension has a
-- Added 2026-12-18 by Kasimir. Paired-middle digest, signer, verification
-- unchanged mathematical modules in Sikloon-btc PR 1008, 95b69c39d6fd,
-- modified 2026-12-16 by PiHiker from matejbester PR 974, 92c84d219cf3.
import ShrincsGolfCandidate.ProofArchive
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
proof_archive 2289 "nVXNjtM6FN7zFGczUtNGbeL8jzoLEIOE+BGa1ZWumCqTOjQ0bULigZlBrGABr3A3bC4CJJ6CR+mTcHxsJzOdUiRWybGPP3/n+47tVjTnmThvODwoeDlv4c2CN/wOwAUcwtNU4N9l93el/9pu0bO0Ef2as7TlXXJeNK3oopZn1Xp+LSx5Jqqm7UaytGn6ndo6bXqoYj3nhs+c5/AiFRwGOY4o0hYcHmE8voAJuJ7PgiiwYAhhEHghjCAfX+EEi10/8pMojFwnDEICep2WxfwWkgSaAjv1Yth8/IrhJYVBoMMrCkOfINIs47W4haGQc72C8CI/jiI/ZAlTQFRFjjOux+LYcUPHcQjyrDrHgpFXjZikMEHWY9J3akokkHqsdJ5u1ydnUbp6rJXfmUDTxokphL4eVGZMIYmRU49EpiCQzlK2SD5BkDCijhnttjW6SQ6PEGTz+ZtU48DUYJO6B9vcbFL59jAi0IJbbmJu6NtG0gNFfE/65Hr6RKVvPn/XNWTLm9qbs0EllFzAa+WHkmnUSTFUQKpObdcIkye6FYdd2ZKZsW6Em12zYdQpjR3syz7epULnq8Q/6PC3UmVJYsGrhq+UNTPTW297i97BYIGBbuRc1tt3IPmZU/+dXcqDWaxqqNblJfxLc7bJtTWArVpfifscUgFDXFat+Iv0GpVsOdP7ve2E1jzM3rXVkxqQJ/VvaGTLv2QhBSHk/SR0UxsO6HzHI0OLW6h3CrNFTDKx1Sbj1RI75uXxq336qF33+6Rb1ZiEV9cWs3wPsx1K2XqrPxFs+Evs1p1t9PPHDYYYbj6+h9ruJVW3B4l5g3FTrEVT0dGxF7Xd5KVsXwB+kWYCFsoA0zaL2urYrM5LUdRlkRVCviCMzpm8khCeRa4b+/oKA3WpT2DgJUNMGbIgkKoxx4+8pE9SoXlAJuYa/PTF4PZwSdKfavwbsFM/lucQP/QE+TJQHI5oiVzkyhQ/SSRThve+WhjJLzKi5a7DrH6pkWjOs2KOd8qSN2temvcHa958+I/eQIRhjnuDkoGQr6elUi15I54yfASNhErVdJ3JR9fBO13CSp9U6UMVf/ofXBrtIwnkhp0gnu/QhI+Xj+fFUpyB603c0NIYVMl2HYaFqOpZU1Ur5PDk+OTR4+PZyd37D/+Rhj17NDuRxcAprO4VAjxwLbkT7WpIDkKX6aTYsXbv9Qs="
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
proof_archive 1735 "pVRNa9tAEL37V7xbJBIMUo0PaV1o3Yb40A9ocipFrKV1pFjWmtXaiQmBnkp67R/IpdD0b/mXdGZXUuTEbijFB++8nX3zZrRvxXis5RIfdCJ1CW+EQ5ys5tLH4QBHYpblK4zgHWUFQr8jXPIbYcSu1FdGzeq8T0YY+SBxhPW3H2C+XieRE4hkKYqYsjRlvRfGhzellTs6okhQZAtS0ODE1AEmiwIZBi9RGGg+l/kQ3YB+S5HTyW5IiIs6JpVKy1ldL5qpQm0Wne7trOulFEyx/v6TskgG1UajXNOOsHstZI8g6ral0FXUzEUyI0S2/bEy6e7eE4qayb7LkkcTyKXBkgvlopBvCU06aI10P+BGWjqX3bBLGP+FzUhYw9PzeKxl61RsQ1wqsRt1uEexVbwx/6j6eVvR1G8kFvLSRHORaVydOonXVJ6Xpxgg6GN9c2eXz8Jm2e/5VpFnuA+Zy9hkqiDZxxS7a9hGz7k/upb9uhOv+XhxXhKjVxqhDc6xT1aANxfUmakXRJr5vo+BPVqNoT7h7+TaxVOxkIgzQqWGwbEjiS1Jd5YldNo6arxyVqARIaNlKpaSbx/u9QZ4gaDnkrEoJipP3O5zqJk8E3RKX+AzaYvKRRyDJssfQBzgIeSVqbpomC0rUVoS/8CNLZckoIyEATfYDQ7akO3PwVuzw+3Z4ReWOMnrl+VElubBw/Jaqdx+1Oopq75w5RZeOzfb5Uet5tZ/fKdkAm/IVEzKV/1f7MhMf/HiEBORl5IcF9T2owv6i3CjFw5+2qBOpDPH1b3SazfBNCZkffMVYyhY29J3q21pux26LX6TWiFE5Y//N301xWHtdK7Sxqz53UXNCqMVUp6NvBSxwfr2jjqI7l1Pm3xpNsBdDwTnhuvb350/"
section
attribute [local instance 10] Classical.propDecidable
variable [Fintype I] [DecidableEq I]
proof_archive 1050 "jVO7btswFN3zFWcrhRJGsgZwFzcuvDRDsgWGQFuUJVgiVZJyogYBOhRBuxUdO/cfuvdT9CW9pOSwCQwjWnRfvLznXB5XSG1kjbVWWelKrUSVWicbsBnOcS2twyIBM+R8FI6sOVlXTjiJBfrHn+i//qLoNkYTnJ+AvitHTRpRGplhBkNFK+0Kb8yxxTTUAG0thQK7NJk0NlyVtwoa03dDgxlyUVkJTRmR7YRaS2oxHgbYWORM+7yGmbdnCV2VYEsDTbHq6Eyrcl1lvjE55hY3/eOPYYJUfmrLHVgllLygMSa2q2s+5hqjsyWdEE1TdWOM+NoYipXKGQ099ntt/R1Zqy5dCystCuLuCSZR45N//4R+ZZ42miqWAfChfvuOXbBtWTfQiqpuBuY5POkcFx7eJDRIPbQ0mByU8tSlQoWJ47VKbvbXFmInUXymKftvX9DR/71wAgset1DmiJsmCOw5kWCa3/EuiXsDXCEVvYTxURw5k0B6Zk4TTHH6tMqXyA9iP4I60O1hcxDa4A1o4xoDxQScR8qtW564UTEbrbNBKvdRKg+hByvWI1ursNHtGwhO//77b2972cyGFCX+dyEGiqLe7g/o7YEu8OEPNIF/4YPegseOqM7rgCqL+cTGorTWSoPm3ZcOAZLYPw=="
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
proof_archive 4059 "pVfNbttGEL77KeZIAgRjMZURGXCLNLDRQ1AEMZBL4BArcimyobjykpIpBzkFCNpb0UuOubZAn6J9Ez1JZ/aHWlKSraA5KLvc+f32m5l1yjOYFs0lnMOPRfOGJxCNz2Dz2ye4Kirwone49eEu55KfADTiallBC+cXsPn6Zxs24mfWBG1Y1C+bzde/UKKoVp2INhiKDIWU2TZcsRKFSp41MUr2xPhtLLJYWYz5LXjTNUoCJDmrZhy8PcaUrK//gwuIlby8g7dGVttSGgHgTzgXaazdlA3oqG981JLFLHcCwsxD3jbHhID5/P8A2HQq+QpeijvjnXA/+86Hf790t3Dm7iadzk8YuaP09JkrNh67OzRota6L9khPfYOTh62nyKVS3BGXrAJqEJdMagvOS+vRa9h7Tt+NT2Ve28gxKTKikiP1D5kyycu0hidPAEEvUsg+HqClYuaIrgaZGTmriFZI04COCXtz3i2jA0T2lElUDluUW0ix4LJZhyOyBd3Z2j2Lhqf3/dMIT323FGJyJLOyR8fuI8EiuZAplwgF3Z+FFa9A4bQHC8/DRHWOJj1c+Wa5/RT5w3QJn5FCKXIM0C7SWt8YOavqOy4P95iJJtahaz6/UO4aqIm3vcZERgybe+SyG8Usu0EyqwrtPkz6NCRGawP0D0WpMYaNxPDBQ992aS7Cbi9vl8WK7jZ9IaqZVCUQ1uv5XBPZN6xmJR7wFDzWw8HH3SvkBaXAkoQvsO9YvJivOav0i6pG7rxRoHiEw3MlzVO/X2+PAalIoXkZdaXR47R/0uSYIp8j5eoGFzv+FIzbhHS4OmfPjbP1fcpL9dFllYkytVonulFq7NhiUa5jUo/V8gZPecsS6pHb2DSK6VxPqw99GClPGxD7qHhh491fGhZj08NHASIy/KjxgW3hmqJ1iwXVHso/6DBsdV/pz77r5bRZL7geN64dDYT+NeHsDiozn3K24sAVgYyFIaDDqBy1EeklRNznckZMTMOsboA7IlFPxMsw9fujOXfxPdxrIH1jVN+s8kRpYwSeCwOPujn1mtdLHJSEUymamtxc85InTSEq2rzmc1ZUJ5WoEjFfLBs2LTkQS1KeiBRv/hiabJ1obpmyTosZXtylUwq/oGOeIvroabeKPZzD8M/fW+u2TPDb5tdP0AbgmbA0UVqfQMFnA+uuUhZVI4WqzQB7pyaMhivf1e7qwqB1JTm3Yz2yo3n0dDyeRFbkVZG8PwwnGXBazQsm5ZoapJxh7z03SpvPfyjDk2enp6e+7gxklrpQB6VtM3p0GAv2Q6T7YSKkRN+POjjYLtEJAUu4d6BvQVaFGeRUsXreIdLG0z6RUXfRJq5Yg/At+evHoklr4KvXHDSyFhZfE6EjAc+KilNsx+laGgQ/xJow9rlqszzKTAeSSmII1JEmRo92dXoR7JartnH5GNYa4D0VPcDcFLYi+27vV0boNbEmyB0qtGYadrMwyYWouQYVCY3DMVAPO/W759109JWRnwHN7Om+IWHaPMXMHm1p9k+zB3NRfZ0Kp7thdrhK8EgNiR1rcb3gSW8CwZ6EvZ6hoO9xuCdUYXsrzEm/e0E4PsxBXcwXICqcc283n3+H/MZJUoXuddOrdz/ct28493Nv9DJnVub9QWiHFhVvPnJGmzvN8mh3bPdH6XrbOHFW7mGZebTaEA/N9iHLTv4D"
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
proof_archive 7271 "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"
end ShrincsGolfCandidate.S2769.PairedVerify
-- 2026-12-18, Kasimir. 2,753-byte executable, direct forward decoder.
namespace ShrincsGolfCandidate.CodeW.Paired
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.SelectorGate
proof_archive 2096 "jVTBjts2EL3vV8zNEkAIu26yyLpwgTZ10QJBu2iDXIKNQVNDi12JVCS6toGc8wFFgRxzTb+g9/ZP9ks6Q0qWbG+K2pDEmSE5b948MkcNDcr8Z7mFZAcz+M5YSKZvbm7SlCx2z+YXACV6kDSEGrGEp1dTSE5GV9Nn/ei6G1w/OXhoCzgNJ9dP3lynnUFTvbzHF24b9qQn7X+w6wCsGIDMpuM/hRKZXQl2x/fwHY+Ox6cW2wFiLU3zAqWGRBUbe9/CKrtKxSqbphd5R9XzwhmFLeEmgm4N0pip+gVLVN44OxC2C4T1CTpnxU5VSGuxbBdEOqXucu0CjpFxZhIMgIePn2oK1CFcd9Mq0SeaPnz88wD265J4psbBN8a/QgXTp8x4QQ5Zlm6LOcjQZ2w3pR+Q68C0bbfYLEB2zjU719LjgiFoSvWbLEXB6cb9aRpp1whJLytN6Nb04M43cgHrWETSls4vmF4xJnUVilnFUn2BrsEqFLIkvEt8+z+KCX3sa5dQwBxyVC6nMMGWATADbXR5YWzrpVUYN/iW9jzbfwbkNrlclVTTOM8cVnvKtbHalfmAQCmsPRAzJqeosRqbZZ8mtCWCeSzRT3XQT/L9y1vXwj8fRpoig0/mzbPLy8s09sloOCodiC4Lratob7fxsQEdB3SISG0I1lk80BqBPErqrEcpI3vx7Id6V/ulki216ig5Bf7+C5otvI4LBa+il9HLmmopjoajft59Gfrw+dUW1/3qMLwbcfhSNmuSHV0c4TuDH6WHh/e/8zf9D4Jv6ZBj/gobo/fZDx6rSGglvSqGwrfGF+R9F0iD+VeRPHZEjmuhBKWhAHXC81kgrjoodVbqL4JraAofW6FYfOetiMtCKz5TDF82QRc0VuPr5rzQeNf67jLvJJMU7DiDN4/I+2NzxGs3mSVwUsDD+z86VcyPyehFMrQy7iUGsd1xOCoobsE8w/Id7z4RaiL8JN4opIjWVPWp5PzkhOpJX8ywBpwt9/B6UFxsfMZYM2N/XbwV5yLIqvtDrHH5wbwLzChHZ7jZKO+aYLNejfWNY1pIwoKeiJt/uJPKjyKCOpHRBUhtyOgWtATKp/102irO1xvLa1BosWSaSVrRPCJkKK47G48VNy6AD1y+UficsLOlJelvabSOlZ2VMS4lAisIbtbuq+riXw=="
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
proof_archive 2248 "jVXNbttGEL7rKeZSgGyIraVYEuXGOaQ/QNE0LXJoD4ZArMkRueBvybUUFz3k6PYlAhQFkjxB730UPUlndkmapGykWEjizuzOfPPNN1SEOzhoHy7gpWo0vJIaLi5nAFdrb+md01rS8r2Ntxos31uP9v9v+dtZZLJtTrPZE2uKPD+jh2W71nZ73i42dLh4rUa+1eRpZc7y99pmxjeVLCJwkPJTahecQzOA4losjhMejOnKJzirLaArflMVHBpX7DKpf5AV7G4KqODyubkraqwyFUqNUIkFfeYznWBZYw4ZFrFOOAlxLOwOLuF8Ace798zEwLZubb5obnIyLJar/tTIQhgJ5QSk756Enx7ZuKNsF5dwfQsRhipCeJJiXWDWA78uy5RF8YJ+f/z+PovB4LRE+ozW/XSgzWmgzSjQhot8JBA3joM0bZAGDgnWSCRoeZ0hIF9T1FyqygdKW8AQHmDWIAzz0E1UcaJNOi6TDIUqsNtvTMoQswyc/Vge8ELpnzGEpwsrFbsV5Y6FTEZnL2LUX8MZrSfQbua0+dyU25sWxrRaLp+uXJPtpqhkmFLHhjnc0zEJhS559xnH87rdFyb61GbCW+u2bweXFZQpRT7evSXOjnd33JPN1jOGvTEYukVLr3cPjinZu8Tz3raKED3QLCx0rbAZjBkddkYxXZHTEHG8HhinwCgggdItp4sxVHU3D71zM3F2mBqVV1AW2S1ctUc9M6b2cECpt6yBNzLUcHz3wSIzkhBzz+5YD2J+fPdxiq+pqDWDF0jCjwMaycTkfqsKhkSlm2HtGOyhEwNGCKnYywzOmNMpQwP/1bavLZF7hMRwNDn/IBUjMgwJOeZBWBYtJUWpA7YUKvPKOthJGpYtkHwSNLfrUDYEl6o8KApe7zL4nb+N899/WhJHDD7ksnT28FPGlwrVvNRC17JoAvyVihLNbZ73hyqq0Zb/DIa8tXXadwVXJz/Ra7hpVBFT1hk3YldmUS9RLrSC459/kas+tAwx8QQooN9vMup8QCupvMd96XZynV1jmXVjh0xlAM74JAVKUncqtUg1ldRhAk5MVHynMSdx1ffKoyd6z//xN9RmLGriaX7+qOKcg33pxSKE2m3l5eQqei2LtLXeizFSsdJN+96NKXYnKC7TOj21C6qStMFVyqqiFgxmZDyGNnd/w4Ovygh/ET9JVWMksMA6vvVgrE84ESj0CuXo9Jer4dmXz6HMMZaz/wA="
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
proof_archive 2620 "nVZNb9tGEL3rV8yRhAXCEtrCdSIDTVK0RSO7sOH2IAgEzV2RC1NchbuyqjoBeiqSW9FLj+mhQNNf0Hv7T/RL+maXpGhJKYI6QLTcffN25s0HKeSMEnuxKmVFwTXpFZ3SeWJDClKsrmQhU6t0ieeqOTkd9YjUjIa0efM7VbR5/Qf+f0yDj8jmsqTgRutbE9nkppAUrKTKckspVWEYZdI+o2CuxGVS3rq96C4paDIFoywMw3UlzGeWnCtVYyFFJlsThi8qdZdYyRfqSs4BRgAxwHSfGjj6XBnL3r6ie0ml9xzrVXMUNIDwFa4mCnI+egLHL74mMLDRCkGrVo6clwphQotTZ1PgNoHLRrTybiofCGE3KmSZ2ZxGIGvWrBNOzHKObekeN69/JAHO1qDPS0cm6Njpm3aecdXNGjcki0WxpnwVDfGQJ3eScsmHuYpslZQmli/4dBCZ9XwOSLWiCQfsmHDIQn1eQLYY/3Lp1P8+SS01ID6M5wDkstdIXFdJbBYy/e9Sua8awYOcl644Pt6Xrak7x4XM7mkXpMmiWwyHhNzWF+87ig9QdZd5T+KbdZwmRhrKEcB+pQPx91+19Bz9Azp4NTnpn/Q/mbZ0/GfUfEG6ROYmHt6np1rI7yJ+6qOj4lJmFJjccWze/EYDGJOeyywJ+zUJHcIdd3B8vtDwOxr6YmzroyvViE4QzbuHW5++z12P2lL3SSJv2XraQBeFsvT40Zl3ordjXue5a5+n3raqRZa0Usgsfl9yzfER9OW6RXk+qqtz2+R+wnjf452Bosxz+4EEpSrl++xhfSiEjhSchdyH4RtyS9+MsVjfuh5Dl1WhQy7LmS4EtQOt0stSnPdaFWM1Mx0lBcYz44MM+fvKyjm6iL7QWjxTmcQEQ8I2b99lEWTtZ1Gab97+2TYsJsFtzCP4//RqINpx7wfkbrOGDxuqreRtF4gDzcSs3JoH6HyreuV9uoIHI6dGQshoGA3Bkotem+QH0w2iJcvCOt2DtjPaKkBU0Q+y0qxN3KqVy0TEN5yNrth7MgiVKWt8/VBGxzsyQACshH9HNglw6YmuwRu5EoEV9jBEq9MRluyikKkSMiThMm5UVl6yKwZtLiX78ETZbyHCYHgCg0x0qgHe0eanX+r32jnyQP/8Svwbuv2LKkkL+VSjlr9MTH7lxvchcL3gX/925F2E8ZKO+2T1wtDojBbLChXFT33enkw9oqIjGmxRQteTgYc9R2Dgys/80cBzpvlQmFlzxWdjB6FMOJ1KxOO+BdxVk2mHaZ45GtiNMX7kpV6Nu1b18hqXsCMdQ+3vN/LFmILZsuRSGp21I3X/ldRSAYh183LiP9zuMOMtyEfY8cQ7wP4GbJ2juJMZf7oApvm7onQUpuNySMddh9kZXb+0mMMXDlDBZNpRvsEHGEkZxrIwoY90W0G1tvApAOGsSOwYRfpNpUU0M7YhqfPa382RRrMNfD48Px0duc1h2PsX"
variable (h : Hash)
proof_archive 5059 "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"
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
proof_archive 2053 "pVXNbtNAEL73Kea4VoNVR+UvbSpBAIGU0oqo7QFVlpNde1d1bLO7SYgQVx6AC4/CHd6EJ2Fm13acUFokcsn+zHw7833frrlIYSm0StdjkaTAMg4DeGPFPABmMhyfJ9oIPlEZLmicv00sjiyNSi7g5zf3H8BgD/B3ppNZLkblvILXiZGTSsx83GCI+yoFDUOIDsFKUUBqzUgmqjiFjIdVacIisbSJRYTlqhAaJwH03Xwmw5wK1IE7B4DNkoqC+/AAGFeZsgamZXljEAyjwkzYF7h5gMXevW2yMFskmiOuyI2gqi4dIadCZ6Kt7aJbpO7UqIOdAsHuYXulFvOa2XflouAmNlZU/02wdlibVhACs/YhwmNh6EJYR08foXHv5GQI6aKAgsPwxHPYdjrK1Xz6b50iW0VZAOpyC6u1NMDoIDqHyJ2RxGN1I4BFWCge+pJn4iwlL+wDD6htamp8C5NYLNZdV4uYVaI0wd7CgnabSNMQpmvM0Ct478N6HYNfHwE3Ct1ZFvn6CEyVKxur1MDxEaKm+R7H+6CKaoGNMSMEifVc2Uu0cdR/EmzL11GrrAxOxspYYFuyNbq5rc1NYPnSgKTOVxM8hcbuNFbmHBsKqPmOCq0yO3LQuV7zOz0ehHO8LOe65GFqdt1JtMTiw/3t7rr1U93/Z1+BpKmGY4ge3sPIn+auEaxDQDM7FPj15SuZ2nXpm9k0z/R+hFAHTWrmUt3bQmnNpcYVhgkNvcSLg9uiMQj7YdQIJZZJfqWsfFaYldCvKPXWCxUQdO2UXfRgU23HzAetN2WyFCBLLHlTBbZcnNHQdNXGjEn/8aOnPirObdwEsYsYgyB2PplJjJW6hc7TTSYdj4lNWBszB/bx7xKpxtsDCtvyT92dwoaGbrOZBmHk3e3t7tZjymSunDYfnw6as4NdGwQQhvXV9cz2sMyt64u7mzu7QplARoe4+OM7mMUUG9H+lUQE17c3gYTYqx4TNQia0V3vAZLac4LHjl58HOgJcGgtwpy+Ag7By9IAsekayrnIkoCU9LC2s3rtCnFUd2Ru3uohzKTK+T0fksYv9FsUKb0NdBfr+BFSdhWOZKlmwqUcuar9sgvpAVeps4ncGl+3JFmpzPXebw=="
set_option maxHeartbeats 600000 in
proof_archive 5986 "vVhbj9zEEn7fX1Fv2CfDnJndEMKGPUeHkADSJEHkch6ikeUZty+7s7an7dlNAkhISAh4OjovPIIQEvALeId/sr+Er6rbdnsuZDcg9jrTrq6uy1dfVU+dqkKrU9LFKo+qID6PyKuUiuiQ3snqJ2pO4/2bPnkJr3xQq1O8rhK8/jDUlYoeZolPh3uEr4svP6N8QCN6m3K6+OL//PerH2j8hrzhp3VRVlQPyMshY9drOpL1YaLqd/mYYXGeK025TyOfJUQ3dhw1O6pkmKxCHWHFU2fh4r9Znf4nr86VvptTCuuyJP9IvCFxBJbncoTvD/eHY0cp25TBFPUgjiHzOh0MWPs8DbN8kp0o8sZ0jbwD/Ml8n45kF73KqfvGvcz16eLLz2kWVmpwdYVj+J6rZ/UjDmjaPh+JPij+sbGUPTzmYO907JgdIw9B31TUZWPkenEsXrSHbDPeoIlmRXFSsUIgBsZ3Idy+K66rJ0pn8fPbi+x0dg8bh2VRDR83L/KwhmmuVYzFYV7kdN1vNcPtKEuy2jmeBeNVTsDMv7YEIkIMroveeTpcqDDGBledl+Xlqt6MtN+BttvIscLmT2g0oBT1EKz9sAmz51ScqiQUOQ0LxvIs1QPJ8ICLJOXfBL/K7BCD0vBMQew11J82NXR4hPfOswKP2gCxTP6AX1ZdMDXvebj/5o23jFSwqINGyHscQMjK+iSOYQNOdI5YxJ0GdhoKGklHasJCllUWKk/q1ImfJq+JAVKzBcraQF306XN6ahVVq/nckYJdUwIo0oTDdPH19yIfVdlpSUW+eL75zHrAqYJ5Z4K2Cfuglo5ewJWDbPgKmTDoScfXnVQYu6C982RAWSzxg+S0s92c8pH1oFblYAP9wSzLo4ExbMfTqeibPQ/mQB6OeCEYOKKRrP/6C1WrWVXbFBB1MXjaMckW1eVKg4EmWVUP82wRhGWpcJYErouam4MdOqYNGzwL5zVdfPuTAbKOFwPi4B1TeszRg1Z+KU8uvv3ZRS5I+JAOpGkIIwtQvSotzqV7nAjgB/h/8dV3qEDuBY70CVdVpOZZpHwDWcSozYGKEpYyANIdcJRjgDQ9PinCSeLshPQ24gRP3TH6pHgjl9fWmNTg2OEs7TIpEwl8NNSURhvoEpOBTDEYlnAo2IDuaG6LDZV7dhl9zJJag8xBax7CH/QQK5lnY2zqA50lAHxgv1lUcD6Z3mr3pJMB3Q/rYRhFCOgMiMznaoEqj2sDA63iLFfuTOFUVr/2L0UDMOTfQdPTsCPLa13cajdy/DJKM0utYq/Cyh/5ud1Dg9408235ykEUtDBqTAwkfQ4RvYCmtDDeF7MacOEa4JKOgHLB1eeEtw2skLeIeZ/TD8F2+XVuBbBIENkQ6ERIRVuH+1UzZ6k590uJM7roY15p2B7R4b3dCnqozyC1Sw0o2YONXupFsnO9m2ob8mPTzHSYnyD3XYNxwS6NQYrx2OfO0Wg2+7d247Xq4gEl6uFkoxu7zaLVbeimhUOEJRcPMNAwWSCmcqKQf5BSx9sXX/wPqwbqDPNKLUDOZXEevFC6MOtRdhYUuTJkMm+3pvONE6ZrvamVRc/IFRrOC3P+Xm0ncsWFmAZQ/NKBXKa1Q8E4efeLSNFv3xD/94033hJP70vmU365BMHdbOZ2b+ck2cw3N+kfHVZGyMkSU043Dl9idhwbTUvDd8JxW8aV0bZxZfTycSVoJpWRpNg2gfYMGJM1/h/uMDdjG+2YckQ3WytNitZTecvJ4y2REHox+4PTsLR8YxdQIYmy2e3ziJWLF2F9LyzNTn4TKMvCI3wLZ7tUtU23Za4CVbY0dN8xnloyX91ZAFSerMomJH4j1r5/2WM6RmW99nmLXTPyGC/SK18oDSxTXnyFyx6G4qdTe9ezmpRt7HzZu/7XXvK609w7nqmsS96MoGLUHLxQNarEcHN7p6B/0n77tJSp6IrWjf+okvcuex8b37jKTexKt7BrPK4c0LLZK8+YwR7EyB9555lWdwRN910behYsHRuoxCW5HO77+GqLuWvM5t6dzvCLGkzPpEcfuQNL7zKAMDrEgjQEKGVE1sZux0gi3TFNfDNldnenfm7f5rDuuE+N2n3L9W2ABJO48a29TUrvOWPPuN30mo3Mk21L6dwT+guYNbZ1rA0V9oYjc72QCzjLVL9QVLrkXYYl7Gkmmi3HNHMXhyLg2gyjYMZxh4hvaK7fwLumWtmrwyYdS9+uar2a17iL0N17IXrgS2mHc3G3rh6suDFyhJ884sb55BH3iQ91UdJ5qjQnrwwzLRSV6feKIrLFcbt+1gPjVYtyb0eZ+KL9YRqW7VS1mhSJWN++Q/Ee+FIwBeZZcTQGS/Ib+IQ2tzARXb4Kce69IgW2DUAyYKn74xS2vR9W6af08UZKsNamBK+7lOCNm5JPLZWfsoCkt4NwzDQG9/9Mq2hJQpB2OjRBHTTxnK55hoHzb/SLTzuiHHRYgQ+Xtuh7lq4NjyiMIM7UIqr6kO+j3OMWK3MiQlY1E6RZOGw7zqyy3Fj34Ngn32vXrMRB//MwJiq/VVWwpi0QTUhV5u40LEMZwTyW4nrD01nFHSzigjzgDx4hBZafqy1i++0Hk8WQ7/wVZJ56FTg0cqSkGe7zJ3TbH413P8JANmVnlQTldqH10PrTxnvNrd8B"
attribute [local irreducible] evalWithAnswerFn signRounds rounds eighthStart
set_option maxHeartbeats 600000 in
proof_archive 2493 "nVXNbhs3EL7nKeZWLcxuLTl1W6dqkTYIasB20ihND4a6oLTc5cpakiK5ltQgQIECgY9FLz3m2PY5+iZ6ks6Qq5Vl55DWBmzOcH6++WY466XQVtRQGO5l5oyYwmsnRA4n8E3lX6HYH3z+Bl6XpDn1osZzgcen3j1rPAoLFF69hH/+wL9vHgD+9GRNBuc8FyAhBEPvAhYJnASDIqVk6Vyo0ksY4m1qtEubM13C5uZPvFdaTQV8CfVFODwM6t7m5hdY4fGmjcDgVJ0LezUXsErIJKbf3PwKHCYwpftvJa8UihRgK032pGmbU+SlcIjmkrMJm47h4AB64prPf6y8fKzcUtinCuvpuapUL3SjctfV1v8ULsdJkg7SwQ4HoXUlMvGcWyfyUVUylKk0rGfYFbl5+zupy4bbPKjjCdUhCsSyKyTj4XEIMCXUZ9WVgF4fDqBKgldAn5bCP0Hbw+Su/wz9b9HMArppYxnw0goMVXh3rvO9VswSssCr2K4Qe0axh+BtI26lAHDV5LFvvanqWXAdwj3fndP7uL0WtirW5zDR+soRs66M5Xlt4GQIkzU6S36Ng6WRWcynl0pYOMTyBvDTHnw0v+A+rXWezT1k0CPJL3Vm9DIjmFnSBZvHYFMaSl6EcP1jijAafHb8RVBSkGACh51bg26H+8xGlNCoQs9z+O7l81b/CHQtSt65Tshw2vgMid/6O5ouGdAm0NsVl2C16KgnnuZ18+6vJRsxuWTSMImHU8VkYzbv/qaQwSUj0pHPLPwiTFljHypLae+EMn1mBmztmDlqI0gDPasbL+AogNiR8gkMkmTPWy7xETOpWHgzTGpDImdywiSKQuV7sMJouw5Yb0FX91LEV4wkBsaQCSl4nk3oyaExkrHcslhUYo7xYvyslXBqFv/j5fZj2v/+4tEvd1VtQKv5GrhvUW0x5lYbJHKFMOGsch4udC6oqBUqVm63BY9wPQY7XDyjJCU/7ACOYDtSdgmXm7e/gVyxEChYZHNR+DHm6m7rlJogcgbYWsDegjliEDvTgsGRoL6N98DumloYVihWiLZ1nQUuHlWK92/KLMQSBEQUlRIUp8Vc0JSO2baEQo0fgVjxqQecm05rdlqcZ3JvR2o7TAEPg68z/IdpKuWtpk0j4xqVeMK/rqWiEKE6KbayiXLXFhFmL+6bTFSlDA9m216M25Nl6i1XjigNg4tNKxqF61VWMPwq7qIYHTNntya27Q8tvYwbJD7PLGVoxz6a0sigpZN6iW3GPQ4fbwndzUQFreU4aQuJ5TIoYvvEoivIhseLySLMnDDe+Vwc5El4TvjQCEIuphXOYlT176sGe6p7c44ZQ/p210USR55bH29vTaVYjDtduzrNRwFvY+h97X08Wp5nIONXRPLyDt+B2ZqbzIaJDEtuFhvMy86K9v3PwuqM5/luutxe4C2t7YeH3fsqZZNK5R+ult83wq5ZwBBa++LZDxdPRthK3BiF1TXYYo5+9sNDmsZiv3EI8RtIL72tAwl88C8="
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
proof_archive 2772 "tVbNbuREEL7vU9TRFtYog1iEBiaIBK1AYhNICByiqNWxy+POttve7nZ++JE4oXCEZ+DIZU/c9wH2IeZJqO62285kNhuQ8EjjdnV1/X5f2a0Wl9wi2AobjTVw85UwFpISFnDALax//cPdU0hUkKSweAJ0Jevb30HA+vYWngll0M40VysElUEJIoUlJIkzNYjTWc1bKNOZ6WpYLOH8hswIVXS5FY0CBVfCViT6CX5A3cByF3Qp/bPp8pz2ReWFV3Da+yNDzBtnTiMjhQxGj73QC8gz422Lqsh87BDEzkAvHvWMUCuJtlHZqBRlZ0/ajXo1Vwq1YfgSkhPQjytRog79KaATaUYm9mklaE1FC/acQMcqdapsZDFskcC0Uli6v/4b8JrndugaAxakGhWvkQmofCAVv0SockgEFDFEyGXvl4TL/mnHPw2O3TW2qBha5K7NNgWZb1XRt8qIuoVGyRs4JeMZ5Lz9zGaw3xT4/YwejHsSJVO4gsq172wSLLpgY6ixRL5CQ6DTMCfOSCEDeUl/lLJ42G9yfgMF5qJA8vL6L0jmHwxelzBPQ0QbmMsbtdIubWJJR7ikslO2FLGgZt7VMzZKcq6LANcMTN1Jggyj231EnZNSXjGDWMCPb15RON/etPgzJBFdybWh5aHmucT9hvL+gpvquEVqsIfBAWWapgGCjsdR6Nm87dybVxGzovRVpjpQQArI1e7ukiiN0iC0nUY4PQuiwPH7+lPNdFAdeuWhC598HHAz5Jw3xhLLVgqSigJ2cVGavgQL2BP2O4px/v5HJFs5yZcWaweL9e0vNBjWv/0J86eZf7JNawLHc0pwTzb5CwMVmSLbR02nCgPeKplRXtkl4Wiqt04y7Y7sk/asbcyMOOkH0k4GLAtdH2aUhvdgToDTmbfqtnpoOvCM3rNpe7NJkOxcKC9whaA987bN0prnqFd41FwNw2yLYhQYfPk8oHjCEELRzNGX8aJ4B8Qdwi9Crt69H0JU0VgSNiwVvS10yJ7530UfHoGKcn7BJI6nLtwyp3r5+deP0OzBTByixowHvFSxn9qTualxxe/ycPo6CA0NOXvVuxDkUvYo+Tc4fBzejg5PDj4/9pxYgh5RZSpHjm0ZzZ+CROa6cHoW4zRusDvt/zvEA7y2H+7Mnh2PXVssyU6yUakYbzqzVGoqHUGUqa42kwyTva44oQWT9Jai2TRk00ouVM/8/0p3OCRQf9OhFmjga2fwIb5vMtjS+BU8sFj1LFb93rsp3LMHS6HQk6uPw8MXPmWeP97Wvc2klVMy96RhaTzSY33rQeM+OKJtEgResnu/SqVbrW63G5sxFm0k1dTKndN+1odvj/HbZPJ18rgMWl1uhPp2J1tNR41/AA=="
end ShrincsGolfCandidate.S2769.PairedVerify
-- Modified 2026-12-18. HT0 capacity for the 2753 signer.
namespace ShrincsGolfCandidate.S54F.Row.SelectorClip
open ShrincsGolfCandidate.S2769
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option Elab.async false
proof_archive 46812 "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"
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
proof_archive 1266 "fVQ9j9NAEO3zK6ZcC2PpUkYEBAUSDRSUgCw72fWunbWj7AYTIdpTjg4K2muQ4CR6qO+n+JfwduwkzgnOxWpn9s2brycvpaKyMTUJRQXN6GXmqbv8Sk8jEpZM74loNiejYD4iS17LmoIhV04iSJiHNprA22ykZbI0NyUJrRD9WvrkmSlfhQgRjBemIRshxxcXTQif0MUZrjjhRA1mxgpPb8nhLrQD2lH3+ZJ8MC1MS93Vd6pRJjOeuAS3FjpDyiNtzZQ+NJXvEKGz95Iy+mg+gQ903CbIuMluv0c6QLVKLkgf4Pk5HJSiwv321yl6mAwzYKj7HyPPFXNytVba1C2NUoldh2Egi3C6aQnQwIwz31FjZZFFYWIbqUwtqbv+qbY1smlD88f0JI3paJekS5Jjd0u67e3u+gYkt79pW6tmteR9cR1uvTI+NcpRa7ymip3AyQ/ZwhPGLjKqonOvyEO6Kkoues6FzupC9hMhKEkbxg/u8ugu2T2qIHjlnTKCa6gFOUqq7pakkimG1T/K87fnGbSZyJWxJEKRiC6jZEoCg/v2B8uuTBTdH2IChkMSt7N2iBNmNi+x7NNKjjSsCxYEVjanEmeQTcFV/nelw0v5j5e+J+rNfsD5Ll1kTjrO0/biPORvcp9hkhCGibWJJTY96HaKNvRA1jfLoJVPG5UOpwwdaxsLo9J1gwRo3m+y2pHsJXNvjoJziLGWNwGl21gDEw3Jx/pAqyeFjGVtH5iYZ4ILK+YwkfigXsa39CYoJ8aPKa1lMVpJHP5ZSbZcpm6bY171Qq7QoPIxyXeTvw=="
omit [DecidableEq A] in
proof_archive 1527 "jVRNb9QwEL33V8wxkdxI7bFiQSCExAUqcSxV5GSdtXcTu7W97C5VJU7Vwo0Kce0FCfgFcOan5JcwYydtskXAKtr44817zzMTeymMFQ14vhB5aZbaw8UCjuAF95dwMTNmGifQXl3DsTVnl3DyVJRqyotaHFsxBcKc7gH+Elkh+JXw2RM1f6mhgoQmz5UBnSLBR58ixiHGQfvhCnzahXUy7fYdKHgAmgVSHLdXn5AF39stuB59xp0boxfQvv8S4NddJAnVCIo7DU0bnDZhimaOIldiuZ4J3M8qVXthoVpq5Jk8DMwYvP3aE2Ylt1OYgIuDfUj0/gKJJlBskKwWHjjNOkp9S0nxHaAYAP5DE6MkfyPwD63zHQO9MIAVldICaDUv1BySSJgTZUWpeJTHJ6B//QClvTWIkCqsAJjCc6Whvfm2Zpv25juRN6LJo8GsObuDijUvfV+yHBKChQMRap2m9NrcF4I5yDmIEYmsssPsYIci2dVNs4P0H5h5wIix6grk6t7xFJOKie6EQf8wdKRcpSNrATpOgaXFoQ2L5liXCBWM0loiMrdpsM8+/yRWlAp6t6XEFsA2oO7ngxLuVGRUD/b2bxWJfu87DS7zxmgD2PnrQNKboG+Nw2v0MYGuW3EWR4uBK7H2EFWcQkWj6w2ccFYwknNTVVXsTpjd5iZeBqXRzttl6Y3tC2PjMdEdPpg8SdmROjobJR83qYmlpB6WIRNSZh7pXV5jFmsmZQjvY0fsHfUuabcTro/Qkwnea1ktclPl2vh8hi0ZCjaQxjc16SB54pwyhKeb2cd2Bs+UdnjHhU9y2mPQImHog0T6sCcL3LQrOAmrIXmk65YFhuMu++N6MigjXmgxA1jQNGUxyRQUMOxueAp4XYtzBJQy1LTorw66AUwjZnzvNw=="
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
proof_archive 1693 "jVRNb9QwEL33Vwy3RKys7SIQAloJilBBiELLx6GqVt5kElubjVPboV0BV8SRAxJHjoDEnXv5J/0lPDvZ7W4RCOWQ2Jl5782bsXMuKFPGOB5S4ukWPZE+xetRm5dMJ4otbxCZKUm6tUXJ7vOhMEXBljzJVMh6Tk+tyYWrc4RNZP73uKKt6ZS2tunKqRht5OBt5LwySLngTZBN97R/yRmNrt8IQh5r58NPwIIhuYw8k02noHA+FSX7+3R4FNEzaa3m/E/MFbrcrTAENkA1HVPgyRRnofItcmbGIXyAqPMPX8mKHfOaraMklKVDWbnr6DUN0w2v2FieUUQY0pue8h29WVfzjhKFjWTRAtRgOkZvW4YiKKFlKRI1JwvXQvnB68kcMZmSNfr1r/70mAQrFTLaujBVvugBNmwmHTtSDD1rMHSivaLx2/Mv32DA5PzLd7pze5vsCR0qPlrgnf2kHqBfdIoml2gxSxMvdU1AU9lAuQCHKpaMY9Q/7h/FMYNPZeb7hEQ5MWtIpWKEzKXPbqqb4T8HKSKt+twNa6/u/P2nGND1Xdf7UbyMvY6TgA7Mu/C4d/Yj7DbSuc5zK+vpf/YjWTsI6YoCGl/0ZZmILddU2o914bpO9AY7DR8OldgcKDE6WjO9kJXjy8DUZZi6mtPhPWMqEcPGfDwOcYNupYviaMX0oJWDVhX8Z5CxGInNYH04Y97OH3hY4BjTuTR8c3QTHSjDzkPPM3w7PQmdMflypPeszCreMVC0K506aJCX7DVem5oSYO61nn59vjib0drcILdiHAJvGjegckCcO5zI9x9RXFnvm7bGkY5qQL+/9+LJ/YNwH3RZmY13k2y9Gh54qxsaIm2CUeoDpuF/mYvGONE+NiVdpWuLXH8afhbe7eCrj6kx1EEJbgZdahgxMWbqAjWugC7PR3FFW1UvKGmbkBygpqBOlH9umfF1ARd9i4uKZXHXAyhdn9zMIgYyDpRseFVsSlNEzqTPFFjDpGD5lmpTxwY2reW4iLvxPjuO15bpBz+olVGtetYypj050ZZ3XxnU9d9i8f9YbIrXssJ7FN5pDx/5k+4eNQ3XcW7CpJd5CiVl6ORgcbehUxKF/wY="
attribute [local irreducible] wireHWots evalWithAnswerFn fullU payload choose0
proof_archive 1838 "nVTBbttGEL37K+ZWEhUIWr0UTpXAbeGmQBo7seIcAkNYk0PuWuQuuVxFUtOceskf5Jhj2y/oPfkTf0nekLISu4ECFxLB4ezOzJu3bzbnghrl2YbDbk5RQwf0cHriupiiFezHLmf68LZ/x3Qw2SNaGs8Pn7vQUUqRDlPPDKtJrAoIapKKVXEYKI3hXSX7eMZ7QbPzXJMrCvaz0rkcoVJKdRpBGcyfwgpWgDX1MOZSvM+oxUzpB5rHqE43MWZ+u6+FdTYVsGfTzU6Gi1+q6rkJ+tB2S/ZHljRFxaKqnlG0aFCUMpp/rZMhHRJm2rmOU8oAMQAQTahzNVMLbvo9J8r4X6Q9jbzYQS1dvfmrX8qU94b7xqNPjDcUWXDbHRdIEsfILKvryqm8t3dtlgOhizWyu4ugjKWrd3+XI3X17h9ZODWlZZ/0vQ6Ua5ptf4woz4WxLFGbvQ3QzzJnSy8sZd9Immw4nwndkS1fVP2D4wPfli5JX9LkPvASPnkVyJClFa3vEa9Uhs9iZrnErsRCauXowQyNCMolvei0W97lvBIFtmRbSm2yn0ACeI/796RHdxcR385QeFcL2sZ10uE5qUAKWYc2Ms3ZPIXjWvPBr49CN6sVJulz0XcMMRzQjyaccUb74+/hK8Xza+Ba1s3FZgAHQl8V+ESm40V4Ta/yFF+PTBdE/a93y31AQH1BVEDirXCjYpSn8bV6o6s3f1I7oqPfBKzeRojcvqLjMk+EjyIJrkG+SC2CTk+DNw0YlIrJmATzRrByqAOs0W3Eswtj855U0WjembohZ6v1tUdCd8eUDDGryvyOHtqdV8BmGno6tvkz1THYgkaCTMwf1ML7/t8vF24WnofC92gI5FvzSHq5mcjPbr9hFKOBtWTxyJXffgfWMBw4lVLF13zOcIHo9m48/JdR/WTBfj3aAf4GZoh6hGeD+sS7PKnnibGXFB03wTibiHZ6R69NrV6C6VrkeUs4kWvYivYiV4kjRjvRl46jwwX01C1s/kmmT4+fPf75lF6cY5zHyf5G4v8ndixl0Ul/HENjN24//NuRruG+cenoWsR8vp1svdz7CA=="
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
proof_archive 3109 "rVZLj+NEEL7nV9QNmzRWnMdMMpDlMiPNYeDAHiPL6onbcSt+re0kHnb3hIQWTtw4roSQWH4Bd/gn+SVUdbcdOzOzIIRWs+lH1VePrvrKgQhhLeK4BCuHLaRwBV/zysafO1lWtIar5QAgFhVwXIIV5N9kBxQ/yKCKSphNARVt29mI6o6X1TWsPJS3SN0peLoRkNpOwnMIdynUsHwBnGSvwZIh7r+A6XQKVSToUsSlgCC/FptCCAMNn0Ftw2iAIlkhEu2tH4t0U0WPnLZ0LOrUdozQkiSWcP8ApUxyWCkZ7wxwz+OdgNcar9aIb8GKaElePoVsY6AYakQOpHD84VcVy/HdB7M7j2QIro3iWxTfKgEX91capAu/qj10ep3t0qpRrXUEKBvxvYBb2saYbr/IDvgWtJ1NERyDDMRaBsImtUY8qj8xYTSZKA7cJMKk0gN86qhuNQJUOPefXJ7NJwZil4ZZHLRCn0OWiA1HgEClOUvjhybXGhuOP/6C18UBVqo6sApuYpH4WBwMeieqbqiMyjyWlS/DEg4SXzLCoz//6CFc++KVb/TAx3+Wig5Wt47rGZ9sT+VY1Hxdwa0zJrn/iMRIvwtnqWfyCxHGgrbPPQVmn040iu2UD0ky4Pf3hdjDy1ysSYua7a+fOz+DALuzVLe6HY0kml9ZIzZirs3w12XjS7UYs9lELSbscqEWU+aOZmo1Y+4Exclz3F0wd6Z1Lpk710pzNh5prQUbT7SWixATfei6bDpdGIS5MT5vjM/J+FQtJmw+Ugsyru/I+KRVReMXWoKMX6gV6rsTtVqwyeLCrMbK9ly5gbY9lZB1tEu3YCEbqXzYlLpDVgTl3U3TRtxx8W9s/h/bOpHyWwFWXXaTqZTxTBGU1TJUrbTwlXaJUr2Ps/WWROkxnDDm1VcorxzR9xx568qwJYzqUPCpGKmrLAxL5E5LtiS1NJ4orIpvBUj7REaESS35hKfK0Z7xDsXN4VONS2qGKmQa7NaVzFI6pAbCszeQyphi1FxIKp46XmdpidGjpES8F6rE2/YwVn0SMr2qLfs8z0UaMFRi2ifWPIYhFtZjbN06hjrIeN9O0reB+TdbTJ2T7GKfB8Fps86SRL/Vic3VU6kEXun1KUWT8WI0bfkPVuqanVKOTa4bFoZbUaQibkE1DVEc8Lr/LG/htYT+0DBDgR5cIuPim5lpgYdUJXW5ksTvVs62LLXtzpBJ/8eJcnz3HeSFgDwrKwbnlQNLJQRKZDgkbqqE7qDe2LGxsPCaQGyE/O2k1S89q+mupqLRtdpuK7H9fOiMuXbUmOB5g9iZUGWE4413B3lYZGffAI7jNVB7hOLPTc/unMdRkkLUzkd6loZCOHTohOtwMJLh0IT+D5nqqAZFhqRSD13bPmUCqNH2foyfTtiEVIbH73/S1U6mTD/5SrcGbhqBtp3xpJoCsLX2Xts/xrBRaBq2ac9HXWwUw5gmsghlKuD4/kPnAc/qpR+ayYpi9GdCVlWFcPpI0lEfksGXPv0d3/+uh/G/T4zEev5oZiSDSHhPc9izKWGgys3MF92dnWLguvYwZQwMdudDR6EZH3lZZmvv7AvjjC9b1nnMl11xCp2ZyktkSpHGIsSvKRT4KCt6A8P+WN4vidMOkSiEYnoCUItCbHYxL9S64pJKIRCF3Mt0A9fEhPw+FjevBn8D"
open Side
proof_archive 2101 "hVVNb9tGEL37V8ylMGlvXUmWA39EAVo4t6QokKKXwCVW5FJLcMVlyVVMIy3Q5hC0t6J/IJcCTf+WfknfzlKyJFuueJB2dubNmzczVKZyqo0sKookXdKbIlMxXU6oyEnShIzKHTmtKhqQMq2i84MMEUbt+s+lSzVCbgun6ecQN3lBwyEOjZotjGz4PMDZycL4wwVjOeukeTw7O3L204uzkH88DgyKKlPdZlRU4ue30vn4A3rIvwzxvX1Fafn7P3RByz/+xn1wOx6eBk/8GnGqtpbVvkwUtbVKT2bKXVMUOEkq4TMQeOL4ZHTSgzjZuL0oU4mEx3ROR2TzvFVuE4zjZZY1O+HdBkCAh7dHOepCSgPPvSkfEaLE+aLXe/jsPMgwYKx00bT2KQLMz+fv6Ms+M04HALONmpORd3axVf8lUv4Kf6+9Hycp0DWiddn0nFha3M0wUuDH90/KDf5RGGYpSsF94+tVcLQycdbxeIybz7RlzOprNWuUorPxGitmWYcbOBCv5OnygSxYmGIZNNsH8hWNYq5rlbDHG3TDAT5M4L6TviVbfcV0nJ0O2Wv042i84/AFHCZY0xVoqAcL6OfrjlKMWAvH51cvKFOpb9BxqZpKGW7w93JqMCwt+vJaprqo1Bsnne/zZsu+a2wd9mu3eWzo2NBLITYk8jKPjronFV5+/Ct02Lf3NWYm+qZwP6DbNseQ0TN43w9Z7Hv94D61i8rt4nbxegqdLzKxeTK9cxDj/W61v1CkYbqWTn7taGpsWobVbLd1YJ5BMS8pC+zfOZVrLDJqvwW6I1O8UzDbqfNklp8+60JoJXQldCsSfnR5uPz0r0foN0RyPKKaW3r7qmgdD3uifkrw/dKgiASPLm4INWsPr+U7hWyHoNdtDldoe1ubwiVF3rJ/y+23czWTW8TqRonatk6AXd0TCpGpMgbpkIpz6ArsDhG7qHJrsl4jD91TVjerU+A1Ba2I5X71cm+D6Dxe7fkEU9wzL+Y1ve1Db1aAc3+rKXr4msSGACniTqz5BberezVDmkTWtaoy8YhJT2+ugkLxugjnk7Kvk6VK+E8lMssPvwWq/1scO3/wzl7kuJcKmVgrh3OqZTVThD5sCnG0v04fWPdAy49/4iACwwwrygwFkAXe7zJLbm2Tca55H+EXSYR3h/Cv8BMYEtm2NsUiA82b5guTwBwMuvYdUJ1MPch/"
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- Adapted 2026-12-18 by Kasimir from WotsDpHalf in PR 1008, 95b69c39d6fd.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
proof_archive 651 "ldCxCoMwFEDR3a94oy5Bk0Kq0KFat3YSHLqF5onBgiGN+X4XHRrI8H7gcLnWmaA8gsYJtvkODTzNz0PeGj/iBwQvoLlBPmwumIBsVt+pWzUy7VYLZcG8WhAqmdk/501zKnlCkTMsxhKp60HxiHrRHF4mnJHo8ITTEZ3L4YjIaYmOTPT0RKdO9Dxojjj/1NkO"
shrincs_block uhAs := symRun {} uhA 0x1000#64 30
shrincs_block uhZs := symRun {} uhZ 0x1000#64 30
shrincs_block uhSkips := symRun {} uhSkip 0x1000#64 30
shrincs_block uhMs := symRun {} uhM 0x1000#64 30
shrincs_block uhVs := symRun {} uhV 0x1000#64 30
shrincs_block uhCs := symRun {} uhC 0x1000#64 30
shrincs_block uhBs := symRun {} uhB 0x1000#64 30
shrincs_block uhEs := symRun {} uhE 0x1000#64 30
shrincs_block uhDs := symRun {} uhD 0x1000#64 30
proof_archive 679 "hc5Ba8IwGAbge3/FC7skjo1mpu2UWlitBw/CYODAW7FfsSyzJaaT/XsT8WQ2cgp5v+/Jm0F3P7UhmAP1mr4xHt46zFEr9b5fHxsaXIIFjB4J8wV0q6LBMzvP7ILm46sbPObCoNx4bBM0W89sg2bpmWXQlJ4pg2blmVXQVJ6p/jENtdD9uQKrccbess9eN/x22u0IbvQI8SplmkkZZ9MsniWJSEXykEqOiXVPYF0LFrvgeVTGPmQ/c4QAqRMh5vd95a+hE1jzdx+zg6IoILgrvrbkeY7p9SpfpE1s7W1pxqML"
section
variable {image : Image} {b : Word} (hc : CodeAt image b Survive.halfCode) (s : MachineState)
include hc
proof_archive 7106 "7ZjNbupGFMf3eYpz1Y3duJa/gShJFT6W9F4lEotEkWXwgK0aTD2GG7qq1M19i7u87RN030fJk/TMGIiNAWOuiVgUS2OPx3POYeZ3/mPPNPLnTkwg9kgYkTHMvDs7mk1A8KYDuAIq4+kG+nAJTT/ukYEcDn9xYrAMEAz4ERRRhKsLwN/rlz8hluAhJlMK/tgZEaCg1kDTIcbGbxAXmFJrInuOG4vlEYnvyQjkF1XFTjRT/wmi8HNzERMKAl61QUi3G2KmrqsbdRbyFj9a/X38qBb6yRiyvt/Rdk8a81S9q0s0etxwXF9fg74jWPNcg7084WzhPfopIpREc+LCk/xiSviMxYqaxCHkpcZL3qbyRq3+jNmV5NXrlz/AkZKx7GIGOyuOk8oVptwCnXnOnIDHqnQxvp9N7IgE4YDlO2WFD0IrdMldLNNZH7wBKCx5hf4CXDLwXYJBU0BN4GGz29QfT+HpntBZEMthP/BHVOLWZPw/Enxkd2QnCJ5F7EJenAFG+/UvWwJPgv488W6HwyEKgs2PN6NvVjoymTtoQuJuo2EgbS0eFuOHGFUMO6XHE9swaDvVPibjzm/o1Z74war59evfF9OcCj6WUUGUrv0yiEdGBAV/CMKHLO6aKONQZmFSGSw3EEczHtuEu4DdgWiKCCSgZE+o9d34VcfUI2PqMccUEqUewdTjQUxFNg6t8MKiMVSl/oPFMnGxrCq8ymY85T59nRB2ApAefvWnpViq72dJw6P6BZUN125VUtXq0GDjQZfnPCB1/HflAeE2q9CdlKGs9GB8tj8e8w5q3TCsmmEoNb2mNExTtThtGZpOQVK3DEaaUhKjbZJkIhlZOapAompFEqVp218RzA1uc9HtWVar47fL4O3myNWUo8jtlpc2zchKm3GYtJ1qoeyVopJNreDN8VFnMCCU9pzAdzNAmSLUlzwdAXCaByVNK5vdrJtS1OpaIbVGAbX5CN6F1x7jtZfnVSvm1dkCbG8T2NWlFwYu3r9z3Ygr51pBYUb9yQi8eSHZunVWZLdKkW3s11sdDv0OZu9w25ZtZUP+lKz8mVWt9Ury4VEdgS1GYCtPoIFDUl4xW5Us9K3dHxjnsNQ3S6FXKxRVXKXfRVXZ20DFstooKavsr76HrjYZ1c081bXjdLV5Ql1Vz0tXO6XgbvyvqzsI7DACO3kCG0fpaqcSXe2ct662y6CnF7+sqnpGV7cj2sAjTlG0XVcNJEhlY/DhBpLdipSO7tuALxBQQ92x4apvIKyjhRXCmQeNjQfXkR6aGJntz5x5a6OHVdRDZxmr7E02K7V5qvPSeNs81ZV1Di51JZ+HODtObnz4TKQnTavnPpDh9vYW84/PSZlkbrNkbueSWdcQniOWk/b3LScRGfoT8pb3P9vLndb1xeGbr0PMOBzLW+zLkhLg33+WspJepfSGld2y07WkOggno+guGoGA/da5IazUZHPvnYOZlxfV3JAXUdy1+KUj3K9ZOaNJV66F4SRYwNN6bOKQn+0EiPQMMfHi85CbEgkTevJxur7mye24rv07icLnlbBe/Ac="
end
open Survive (dpDegree dpSpan dpStart)
proof_archive 21100 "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"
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
proof_archive 1856 "nVTNbtNAEL7nKeaCZLeucdwgVW1SJIQQJw6BW5Vajr2ON/VP5N0tKVXv6ZEn6AUJeALuPEqehJld/yW0ArWpk/XOzzfzzU/MEhA8ZmApOIU3ZZnZ+PuRbk4nwBNQIFNWgCtDngHLBAO3YguVhdUABWXFcoh5LnbtM7SwtFtlwwTef/JculKw3XwHWcow2xfLsFowaTQGgH+rLOQ7Tk60cefqCG+MbaSkqH33kO6/wdBr3e1ioGw0OqEM5zcQhYKR/fjsHGIWIeAgJlaifk7WEo8fQonZTdBhVKpCwqsReDAcwhIOupsTsNoobHNugY9gabe0iVXGZZCHMoXbBugObqsrg3QHVqrP+DXW8RcqJ5enOqEMHa4pg4QXMfIU/Y12CEMbA6yuWoMpGfxnpGt3aGtDje/DJQx9UwN9sd18xby3mw2844Vg0q3CYsEeicAhJhVYHr4t7bYg6F7XYb/4KPC1AFHo1UOsac/Kh5f4Pt6rgPZWG7/Q8s7mrVplbO2qAiO8IgvUx3+rax37aSJsimOi/QBYMV9wNOijWnVItlMrQaf0b4KNOUZs26Yb0QkvZFVibad4TsNrBmmBXdA2ABXjkkrR6EPTwfr8+xdUn+GiVg9WFUv4enbWdPYjKjTZfQWDGZF/S4+2sl1ff4atFLdDw+s8K6Nn0DoxbdElkaiCrSUsTc9hfCJydjAcU/P2J41mbTyimZPntmUXR4+aFr9BZDMIJaT1RAmer0Ioi+wGLnBg3S+sKoMwjmegBC8WtV45l7TJtg8/jtCDj88xPqPtw89megOxYhEE9ScVtF9SHTY12BjvCNTvX/uPTsABdj2pHneq1L3o4FDbkGzUcobLoJ4ujIPiX5UiKJOgYAFlQgWB1IPJOS1JYiX1TPrHZzr1FoparGCUIWbsSmRcYM9iksIh0zJni7B/SqcOWAQY8+sgkwFPEvrJVYYi7DXNEMnzMkYBcYIWrwOkrA0eV9/Tm89sPUx83VGsoj2KdQqmeDsbgsqMz9qpB9mBaa/lTGBCzTVHs8Ef"
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- Adapted 2026-12-18 by Kasimir from PR 1008, 95b69c39d6fd.
-- Modified 2026-12-16 by PiHiker. The earlier verifier retained 53 instructions through the unrank return.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
proof_archive 1309 "jZJNb5tAEIbv/IqRcgG5ivYLWCz1EDv9kiolbarkEFUIs7s1smMsDHZ+fmYBY4psYS6rl5ln3p2dUdrANklXWoFbwRRmeb728HzJCwXTzw5AZqCCcqk3QN4JMYZwKevTaHITCNDrnbYhagwNA2JDzA9syFFYPM0LjfV+ZrsS3FlWPusUOPOa2k9Vsc/2+rbaFMlmNcfU2zJZaQhgMsHwa+2oleDhDWef0CUMpSCC8laimyCyLzH/JLlAGdUSq9k/TPpURF0Ck0L1JMGo7Eel6kkufT/qeUURaeTf5rbumW5UkW+Bhl7TFpNdX8aEUf+q+FGzOLaZBsRI07O2z81P0u/6QqkjfHqizekmly4iAmdXFlVaVjiTO5xH9pb8s9P5YU8P3EU7ebsBj5Y4LHWhsaLK9m+5iimTMY58CvNcaSzQ8AuYP9x/if/LQaZxjw95uRsSaDSBl4c/T3Evyat35QQuk7U5C5J3LgXul9c1alNtnrMtsn1SarCbVx0ezy9e7dMu2oD4dYFw0+4Rg3aYlA7Yu3G22wR/wM7GWcaOxgN2fgXLL7D3V7CiZcMB+3Wc5bRl+YD9dgXrX3ir7+OsOPpGA/b3OOsf2cD5AA=="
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
proof_archive 520 "hctBCoAgEAXQfaeYcwQtzMjamTeQmiiwEtG6frTtL2b74MW03z4z5Y2vxAeVx+5Ukw/BzuO5cPyEGsqpMNUNpTVUEc4EZxKPgqPE08JpxaPhaPF0cDrx9HB68Rg4RjwDnEE8Do77nRc="
section
variable {image : Image} {b : Word} (hc : CodeAt image b core) (s : MachineState)
include hc
proof_archive 16187 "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"
end
proof_archive 4258 "pVfbjttEGL7nKX4JodrUDWsn2zpdFqmFouViadVWRVVVLB8msVufNONsEpVKSEhVewe8QLlAAp6Aex4lT8L3j+3ESbzbXXWz44xn/vPhm0kVi0KKjEI8PTnL6VWS+VNBt+k7/n5NrwLMfyhk9JqMOMT86yISdyqqyQLNaJIxw87dokhNfK/e/kzGZCZSikji/Xu/AoXC7NQP4yQXjyq/EqZFalCGdAwh1+luUj0R4aCYgJhujsgY0edk3zJp9eb3Twh/j/0gFaRokIpJxavrFUMlkaCZJoW+L6H/N3qB51v6NsmVqAbSz2ErWwSdIc3IiKDyxYbDoR/Jdlz9zlva+GM6eXwwqHw5FRV4rpO9NkYNsPZQTGmwsG0Q7lovtaQuldNDZUj6Qqu+OTL7RLt9PH4UySYIUB2Zu5rG5zKt42SwX6nI1/O1jzcgcGNKirUF3T6mSZJHYA+Zoc2rpli9/YUqekmhhcfq3Z9kc9qMxcDWohCzW6D5i0K96RzsbNpDvfuoEqVqCkqxNMjEutZAVH2gSIa2qaVUH8jJYuDs0fVmhQk7eekYcpXMwM09uz4yNyzyHIPswz7RYTHLKzockXsluRCpHkihhDwTET0bLA4tqLjFD5cfY0vHWD8d/dQEjt50xs+RRJ1ADQS+Vdt5CpDxYaRav0DbT3Rgkbf3H8v9VTr+ioIlqSQrCe7FUrPrakQhWRRZBC4F5hLVGEcli0mmcVWLi6XN9sUTDDY9ZstjXhnXkrXvSV7JghZ6XgSVn+S0ev93nFoQE5eWZ8VTK36yev8Pd0WUZIpmO7SeVX/SwEpTK/Utr6FO/WUxqzb1YcCZSIRIu3mOCBlYMrXknojeWolTxFULiv0zQTEj+A5UIE5u3YcobWekM7RL8hlxaR9s9i4JGufKvix/V3Et6UrsiE6TQqJZPinSSPMfUZGJqb8T4Ar5f4kRch3wJOaZwigxfBS6z7Xic1lLrGR2k4AwK/UZiXNQcZ0BK/Ry22YHDSQby61l94OIq6uzMb/uWi+tuIPnLOgQMGS85JkNTElxTk/Sbv1Ar2deyNdR32HXsTFhHnPjXc7pWew+PyKx8MOKzvw0idwuJU+b6J7eO73/8Kl39+nje4+aKJtm60Era/wRsvosQlfvtA5Klt/CWJ/wkS6c0cg9Wmu5LwdJnhJc7prXzKg1c/2um0dwyGrw2O+xvurrutUoBK1aZpm5ral8ztgl1ou1W3ADmMSQpDcaZyq7PviSib6i6HtLRFUMWzwSqRL4grDS1kzB0gt9JVCWaYXW33Do3f/+bWAB9Yoj/RgXIJR20zY1phZ5uqRnC8SaLeUT34Jqryy0yDZCvNdZ7RjQeLhoKWvXdrqtjVN31vadIW141MmtOahwcVM1Xl+w61y061rrYJ9PNF43+yAr8qJL03R/fxT37kX6Xokexc3uRhP/ywQ5xxm+H+R2dSvItQHyGktVs8xTcTLh05Apt0gmfCPXRq3e/QGEqK2Q9QmHdjjqHKXXtjhV2d75PFWKEDGrPxs6NnD15lcEQhsHjmajg7HIisIoMQKAaYAYB5zIgPMlMTKnQdXZ/JsWVSsbnpLxQHvXhK/TXBomybioUjYNdxGZYwLmGeU7DoGaL3ZbuQf2sIPBHt14hw7eqbiYk+F+CvitfzCZPVcylyayyDj+iMSZp9c9NQt2kbGe1srH3eyc1CdL82Mt5hidX3mVg/jzT7GcEooTWlK8bO5R7EnGWbC30HVN1onjZdlrwNxI0GXa69daNiqCCwJbbpMbw6hjgtMbyXPblOFwy6fyjpySsRPSrZOkc+abptnxIRh/jKD+sj/ZL/ohoA4jHPLFgh88UxglxpzLf87lP0dDzMf8wqCDrWzY9MLJHnoO2xtwH3Yaym78Uk4bqovVddGwYZCIf8jKr37TN7fO4p5Wk8PzKDaWcH353brigNS1xcj7Pw=="
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- Adapted 2026-12-18 by Kasimir from WotsDpUnrank in PR 1008, 95b69c39d6fd.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
set_option maxRecDepth 8000
proof_archive 10363 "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"
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- 2026-12-18, Kasimir. Dispatch arithmetic and final coordinate permutation.
-- from PR 1008, 95b69c39d6fd.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S54F.Row.SelectorClip (regular raw thresholds)
proof_archive 4384 "1VdNj9xEEL3vrygOUWx2mKyHJKBNJogoQTmgCEURIKGN1etpjzvrtQd/zGZz4hSFG0Lcc0EiSNy556fML+FVtdtuz0xWkeCCdqWxu+urq96rLi90SnWiiie6bvOGgpaO6X5Z5iEF1RmeH6smpOP5AVGuG1rjkR60q1y/mLZFpYozunWTooj/g0dPj6ZJ29TUhvYl10X/3KhqCQN4rc5gbD2N6PAQP7ODBSJolMmfsLXA9D4lDPa30IlZaMSjl22uKtr8/DuZUPTyMlE7inMynkVDTYY4DH1CzoDOa02mM3BBwdpTvW+ab3UyLVMs0O2btBaxzCyzq+WweYNmz27ftIGpxfO2bvRiHJeYcVEcIg2E/ZQCjsKEUykAP3ciIc2pqVptTxBEsPRdWS1Ce4Cj8ADrZaXPbRritcqN7zDI+NHQXXocP3r6PRToWHwOWeNNrk7RnlMwpEyCPb2EcKbWmrJTG/y0QcXrOOeAKl1nZb6opzP8RZBsixTvnm1nDnunl3Gial1ThoBGZcTmu7+puqAfbJVj/WMsR84mqGK8Kmuq0nzigozZ6MkdKs/1Uu3TTRWnxioXeknB6WWHn3Awsqp0al70ZlwWF6ZeqSbJPiSFgZTS1ayvtuGSfeRhb5xHc/0DEmlFWRAbwIK6gPsZPaNo9hltXv/RJ3BY7Q851KEPyStDtyWhA2bOl8YRg208u6Ntr3vQdLw01xj3CKfbk1eBEEoHJ1whfYKH2pyvqCzyy+1q41f2V7lpYpPWdGGajLK8sSVOMlUs9W4sgbkhriRUKQvtEeqisqJ0uMPciM8SizpHKuuxWiwmZB8lDciwgCX0Hk9EZ8D29T3gfi+8r0+2QesZvtNl7v0A99XF4B7tThdHiV/qqvyfn8extG5PwZ6kuZqlQdZgySOi7aRDB7yQG8FrtpCQy8BrjiHTTeQt26EwMJ26dj5WGPOdX9to9nmMoHEyCr6U2wnh3Rd6OC4FZRpvJ7QJXaOx3cJvZeGYTNInNq9/omKyey8VdE36BIN/99oqKK3Kc/GUtgVe5/ecDCJBWE3JmOHY4Z59hicE1azjdX/4vl1nzaTP0oQ2r37hinECGF76BVcukysSje0bZaqrRo5/P2k41KxUBfEPuRuhqqQ4Ljz/WhwVW+TVNGLvS/SrOcfGDVqhk/drLryRHYcr3lzrRNDEz6u2GQuqHlGmaKqSVI8t7tqibm/9bSULni6Bp+b5vuz5Sl4i9yx3OR3v5DoGMQUYtmN4dLt7514PVox6gT+hGBCHk8e3cKFp8+ZtppHFaIKfmTx8EW/e/OndZX0xdqeLPoX8+7w0xX8ybnjTg98bR311/9DBJgIhpBluROrt7BtMBttMi1Wb5yNOJCNKYFxMYDiaAUNvqR1NiEk32bLInGZHdhWispwcRgMd4CQuz3w/x9JB2PYsmlj0cEoxKKHbtWJRPG1e/Ta4ZbRbXwOmd9RsejavfrVna+0BMP+TR91eu9scic8p8SR4F8VMtmV6k3XZVonm1a4hd/hsPVh6U9/SyGWSXHmd8K5NTj8CsivRrnlaAj8eQOKI5t0kgjIMmRjxM7GFufWpFKYTh0H/O+y9XafzFFicjMyG8O7aRXmKrULIlU9iUAuM4k3bCJmCY6GUhUDBmZNzCBkHniVQc/PY16ZucJV8VdhcSCML/UzIWMVcEUleZ7rg92GOzMf4Yxr0ArZnxmwRl353VyTgjFNnNdmeoP8xbZa60BWayks9vutbvqM+Hgv4Xz1zfMl2Eu4wjlhR97XlWk5La3Sw4VBeyUYVbrfKumVh1pVtG58AlwXMlcbccLsVFX9Cb7kZwcN62O6I9pi2kdm7pMDqu7/20h1Q4MFA8WCAWok81oIsnWL+UPA4fI3ZWrs5oG91GZcr4oUBBmq10sVCIOBgMDTarsE6ddsf+4+Dfo4cj5TZzLOy6yquMKw1exwiNjR8EH/KgzLPKmBhonN8naXNycE/"
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- 2026-12-18, Kasimir. Select a clipped block, call the dual decoder
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S54F.Row.SelectorClip (regular)
set_option maxRecDepth 8000
proof_archive 2385 "lVXNbttGEL7rKQbIhWwEdbmUadpFDnXiQ4AkMBCgOQgusSKHIqEfsuTKsmH4Xj+FeygQ5wl676P4STq7XC5JWXXai8TZ+fvmm9nZBFNYoxRnokY4hU9CwukbYNcpimnMRolRJ0IKpfi8ra7yK5zsiiqpP5zDrMLFdiWqMZgP+BH4r8F0DE4p4iUmkIpVje5EFhS6O5XVtj28HMkMiwrXNlG0wg1hacUJiQuZwRvwucIwv4FqB7NWPd4HFTX2lz9Bla5GNaWK5bZCuBCVWNfg1BT7o4izfIOfpZDoknxRFSXsMqxwBECVQj1ZoPxIoFoqXgVTQrAqdm2lZDg/YBg2hlm+yHqW8XPLxITs80SWyQHLcGCpuBtwFhVLuN2v6g6cjI5abt4RUz/Lrpe257Uuv6GmbuglFHgtYglPD48ZMHD2GFcEE7sJxnmC7hgy8L5nQyGB7Ph/iOV/x+bp4ZseS9zI6oawf8hrCc5ZLn/BmCbEVTXMKB9xlzKPeZ7/yudjEpn6ZlyLWs8Yscvnx0ZPTeYhP+nMGZ/7rBNDEsNODI7m6FvRi0k3tyI/DgIedKmmZB4eWf2UHQcs6HlT7CPWmSOeEHhMe1AJfQeV+UeM+bYynwV8PqjMVw5Bz99jexkS78UM/P+RcWzzG23fN0156lsxReafhNgjcg874fBZF9vrmmiBhixQQC+7QfiS04ZwYo9D7IU0Ff15ODgijnab1ChBO3G3+Q5VAHu9bOyIMontirZjL9+gUUNS6bqaAdULq5ndUVnlV3Q3YRA+qrdzuM3XYqE28Hv1fwe3JX1/oYVGnwequtMXysnUXnlbJEhXuwlQmsI0PuPouuDksGnWu2s8ScrhNZ0+3f+pGHj6/REcz9diTtLXvjp0jf7koN73KMWpDjwA45Rk0mCeFKl6W2iPOVP4AXKFybQgUbs3p9dALBE2rt1BmbhCyJq3oMt1oLz2gWgdAep8XUKxWd3AzJqP9RgY24h6fdksJZXFNLX30njDxinLYo0LYXHpXdlUO1ENpFYojhVea4O/UWTHeXHU3L36wY7m3nlXnShLqkxXg9cyorfifIVrrfr7r6b22cFaSZtT6AKWkC09iPThgK2+m8o7JE0hek4jUF8pnAnWVE51nuqpuv9D925p6Gw57Fmquaaflyz3AZqK+wjbox7E9ogwRhud6d8UXNFT7cRgWqh7TWm1vbZq2yTXF9s6620Q3SZm2sRH/wA="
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
proof_archive 5946 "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"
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
proof_archive 926 "jVLdatswGL3vUxzYjbQaY7trWsJ2sZKx7qI/JGEdhGA0W45EnSiV5MZlDHbZN9kj9H6P0ifZJ7sdLRmlGGN98jlH3zmfSllhLJ03VoI1GOLImJqDOXgqTkSh9EpOvPCSU31uzRrDDzsgzsKdW+mkvZYlZnG7H8XtgN6DOQL3/vY3oU7k8tPVWeOdLiVmLGnTbJBE9NlLDvlT4P3tLxR4jyyN4OOF9MQEO9L+qyxiU50Kj8E7PAjsHr4tOEdoA9AVjqdJXOmW+mhIxCu5wv7eG8LL2km4V8itm7oOZM53iE5ZLGH7UEowTcaJQaGosNTU5ml+PP2GhOPHdk4/u7aYou1/wXqh67FYXULzYJo/QErCXIz0wtEmowOb2j/HstoU4rGiMk2x29mtyeNTJP0cdqK9HMkEVKkX2rsglKU0Nny/IYxeeWsoJ1VQYTeYdSjk9JA/VURwymzAPo5G4/zibDrJR18+T+jcrfjCGIIDY8vHabw0MVTWLNH9ykVZhhMjqDiLs3B0MScBt661z3XlsNFeQdFUaffPHWxV9wslriVEMKOCAmNhdLm57PsvOMmlNGm6xLG8yitBN4D0qni5tp0c77MPvl9vs7sezwazZfwl6/+lb4cxBxFFpyZbUYT1Xw=="
section
variable {image : Image} {p : Word} {c12 c18 : BitVec 32} (hc : CodeAt image p (entryWith c12 c18))
include hc
proof_archive 9587 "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"
end
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- 2026-12-18, Kasimir. Both entry paths agree on the rank ABI.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
proof_archive 3071 "vVbbbttGEH33VwyQFzJZCCIjy2paB2j90gBNYthBXSAQhBW5MlnxvktLhhugQF6Sr8hLgba/pS/pWd5E0rLkFm0lUCJ3Z2bPnDk7S1csyOFB8CpyxZqMnF7Qd3EcmPTilPwF5aQ8EZFlkwikIGty5MJBRCq7PT8jYw7zqzhzC/M5PaPh+tgaPRmPCrMkE2dBrG1+8KWiC3Gtzd4P1hYbrI9xjXGd4LKG+kePWjZ+7Mn0CMvGmQjpnGc8lIOlEAndSVII9po7nh+JS8WV+ECGF2KsNCNp4hmPm0+/EmekBtdCvUYUTqckmwegPSJ8KielUW2+/AHPmTlQGY8keeGAs97AvD/g9AfczZc/G+RSBMJRsyyP6M4P+bUArlf6/wPdJRVvuHXArWNNNO+++lE49NzWSTkYOItd8a2i0jkho6D9ylceVU6mWeRhyB4rmoVER5AD/J3C91kVfRAv3nBF4xEZo6d27e/DFMPaTd/69A29mX3/7icamn1+SwfPsoroYFRXVRcPywTxinztAXTdWRuznn/t6emS+82njyB+yWhJm8+/kTXEyO90qUQiq4QlppawwXjhQSjnnmzoaVvHivvBBY+WWNDsRNhiGupQ3FkKt2Ne4FA7MjOCGAu0rHbEbPK8Z6zVL88zIUV2gxXrrSE7Ce6XbbHHbmEaz4E30pJNmZeyJGXpMUvHLD1hWcrCFCrUtkrIUn4QE+QJ7nyAg05Jlw9FQiiP3whKdTVPycjSMl9jfkuucHxXmI24LWtrbbes7d3WOrbDpcC9bilbfmkF/WLyF1pw3VFOXxa5Zyt67+UMLWcWgcpWzCmhwklaWG0TV8xTLFFMoXVkioWqytn1s3rTIesUjlrAZfsIU5PS42Y56aGorTKBax/8FnPNMGsBKjFOv26QTYtYYs0dVWKasAY3ClOT0QA1MkWzXXyhAKySwB4bG9WtHmDUMmnfswVSh25ekhEqtLrKwQhTPOj2pKlXWb6L+SRG5EVwmHEFvErj2TJfwefuz7ns8l+KLu/XgdIxpSeF9tJCLh0mscheKmsE1bL/BjF13/ajm3gp7vfsedOzd3Rnoz4S52Z5OlaNcnueHmzSTYTD7S03O22U9fqmha+q+lgRWoe8evvucpZHSHo5W8VKPtDBHgPEaCGBjdVpsd0+pw/7ad3lHtvfysaRP9AqOpJkCeMsY2G1/TWwWnw4U42VHhyuhWstFkOxePLcNrXCi6toiX3dIWAtDO662UykoKF+qcHGnPU2Z7P6vX31aJj2Fqb46j+HWat84Ue+9P6Xt5O/sQeSx0vugReJ0Wjfi8TBVwh7stXyBc5PcIUFq3fEfyDOrKp4Fut0O6dxv6ajUbvlVb4HZVUvUEDdH39X+L8A"
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- 2026-12-18, Kasimir. Execute the complete clipped HT0 decoder.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000
proof_archive 4056 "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"
end ShrincsGolfCandidate.S2769.Machine.WDp.Dual
-- 2026-12-18, Kasimir. Concrete layer-zero decoder image and memory slices.
namespace ShrincsGolfCandidate.S2769.Machine.WDp.Dual
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
open Survive (DataAt halfCode)
proof_archive 2413 "nVbNbttGEL7rKeZSgLRYhqR+IqcVitoukKBtUiRBU8AQiCW50q5EcQVyHVkKfOolfYpcCrR9gt77KHqSzuySlGQ7gWHAMBez8/PNzDezyvgUSnWlZcEreAY/yUqDcyb1rzyFXuTCs3EH4PzVxQ9xJt8vVRaH0Sge9qHbNbp+yVe5TJnmEAVPITylC8Hy6bnKOJ1TVZovL3S56WQYTbMkp1hjWHLNMqYZ3Se5ShcdLTjqLyHnxUwLAtRg860IxtAbDGH38a/az4E8Ou2ZGwQMxvcZqzD2HcXgejqNBsMRQUg2qF2u4dIqeSYnqxmz1YoXmdegjFHsGZh0mqBdxlNJWS54WfB8D14WC57BB7lkM44pvKDvDXxI8PxOldkNOAKPVKHvNVitpE0US24SOLiibI+0HVPNX84hcW1h21QEe8+hwo6gkoQCw7xk2sWAdJTdAnZ//EkVrBsLtV+/ukpAAFk4ycYUpG6BH06+AX7NUg2icKlYfIowYffpb/z7LvbM3+7TP/Y/Kvz3r0XBCZSFEkA4Mo5txVwTuVwzuKyEWoPTNjkr1QoC19dswclmfB/1Wj9N5T3jD8A4S7Djlr++mmLygBZO/yRw0VkC01Itm2uWZfGWlwqSCaAevx97NHwKg/vQ3w8e1Wv4A4Jv6H8HcBsP6tJ+LnY0gH708NjRoI6NRuP9GD46fg/j98IHx++18dFoXDPzIcGbyalwl+g4Vyyj+WGQNBvpbKNpgmgh/MxSgSHfaGZEW0vxG+PPzNUFzipOimPXigtbqGgAGF6xZgl8BdScoJm12oSRrpm2WpCAs+02Ri5U7Zilqqh0eZVqVdrKScxVwRzE3DjcF1KgsBmpu8sFZ0st+Yzt60qFjKmGuGSm2phajc/17AuRnTbfJ5hvF+buI6GUciYOsRwN3OikjfNk1J27X7P9qh2dzKGxOjLadm+bofa+1t1Dwy8QBplFBH/sqrWkuc0qYssqRWHl46fmsVm2Vl/utyodJXwLL+Pnb39DPtUsrFYoR1/p4tWPyJphn3RzhUKn8mdcv+Yz8K8jHBZFG4p2cvNeNS6yPZPrB7N90RrcIgwNyNZhSFOXY3UlxQujW7dmJ2An6dryfvfxd9CwgHSTevghHGEwGgZmBlBoJb1h/9RI3mi+quoqVtYMzZsXF+A11yjXkLI85+V5rhK4dAIMPAw8/PSCketBpRemJBPj8t2FnJGJ8/xt4GdyJnVF8KKwHTWVaCYLem/E2hMpvjF0Vb+x4liBeSKpFY5WCe6Cg58bNAXGPb3lLmCpm6k4fOonbv3L4EhIVBRJp2Gi5R/iWINIMS3ijcQiA1GAOo5rR+DLip3BfnT+Bw=="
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
proof_archive 2891 "pVZdr9tEEH3Pr5hHG62sJFBaLk2lUrWiEoIrcQUPVWpt7PEH11k79ibX1m2fkCp4QwiJxz4Cv4B3+Cf5Jczs2rF9k+hWQooSe9c7c+bMnBOnqtJSBQgX8FIlcpVqDOGlxjVcLGD//k/6hBjJbaZF+7t//xd9JnQH9PD6+Wab7vg0n9n//CN8eXWZV/Dv7/AtZhjoNFdwk2CJEwCdv9gqiDm0E3tFXonYC1zaSNWOd+o2ae3NRO3NOQ1AhpH26QHwebeMMlor0zi5s5j2hbxIlW4KPJTR3nt5ZMH6PXCvatbriU4wL+lZXvaDfKs0XFAWOJwMZNmyshiv2WI/Amf++uGUfucPHvD369l07nLqVcNob+DV8BSlUHHZgxCjzaLMQ2Guqo7A5USuViXu4Iqq+1pqjvzZo+l02q2vqS/91vzhbPboE9OhEmUIjqS9L1L9HQYE8FMCBt8UpjGOqYl6RScZL4F1nuUhfu9dyrTE0AsxoFuQrreWBUSmR4sn4PRN8mbUJnMx93Yyc01aLcsYNThRC2r/7leb4jyUtlmEYC11kFjkEm5SndDaG1C5Qk7Nv2ahytdIYxQKCkvrKWWl7kQQhzxZXhZ9zHiAeqvss3EImFVoI3Qtt0h93HwQWDMUbXERoVvACbau+v1uArYqyrOwO2lKO3uQByaQFVZwshOGEfDfUAcKEQiWIzz+/InRQFcUJ/CrgmA7cStNqkZbacDV2cpazhcdt0KblhIjvx2BGT7XSVno8dBzPHGiCqJ7SY/YKuPzBR9VW1tL+OdvqNJ1QVf8A7nKGnhl54jn1GdYor3nay9VPzzfiEtSlre+bu+Ylf6OiPGwJk+JImG4kCr0ZVXlwXJM64rsIYTbjte3cNsqj67GrL41cZyEFo+JdXn0NTxmSY+HxD6rgcc+X2lJHbM+zARcs9h8gdx1OjeoGTembC7AI074dCJ3CAk74rWRwgKMPRj3eVrGNPGk56bzbusCLKXGI/PCtof7d79QDG4X1jLQFCqtvtIHToxRWZfpR62nxEl0V2c3ZM5Wke9GaaaxNI4iOecphqzFLsDMl1dluSZvtVY3pozXBnBHY2Ts3LfYTSD6DphRLRIWD1cmi4Im6MALzUKF2mQ/lG3xts7tWNh+B9xqLR5EJce8azFWj/ebzIDHE35jncwo8oiyqGWqtT73tP30chtYrJVYbexkJLAgkSqm6Ad7rc+4a92bqzvG6VOYVePbnIkZh6NANic3MI18blJyQr/3KHpp2LLtomK4R+Yfg65RrJrDeKBIliwjeKpCj98uDjW3+RXGkNhoA3+hYdoG+Ezn5f1QRCSJDNaiDVPSH3yZMxKyaaPeAdYEcCyn7t9z4N3HY2OEdafj98vsxCx9gMw65nqxE0H6/ypnqAsGFLtDGsrGpwo2WzyyVbitD65FNwGErduc9dtaBOS3Dh7vNCI0TkxvNRRz/9MfENBVaF9EBi0F507HKY95d/R0KVUF6LqT/wA="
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
proof_archive 908 "fVLBattAEL3nK+YogSpIeimhprSmNAWnMdTkUoLZSGOvQKuVV+PGwQR6Kum1lx7TY/sd/RN/Sd+s5OASqA3aN2/fzM7um07CupB1YHrrKhEuKbF0SmemsyklHYM4pTeVXHJBxycvwLW6PZv6DrgG/mAkPSL8Eo9oYm45XKwFmyuElzP68wPfFHgafEs3lgNDXkgA5XNdX5KVc7MZA9bYqrlZiu13ramaLh+YEXSTKAFZlQzJ7v4LbfC9fxRn9L4ZK6INhK2p9Jwplnfel2RxPRnLhmoFs8AM1OaN0YYbX3I3gSZe+6kiTZX6aE0LLuIzrpZWNFjFw4a2IxhRYtZip4pRq8UtzOJ1L07zY+gb3xQcE3r0/4wTZIjX169p9+0nPafd1+/IVW5EsfeLBfoQyz6wI4afc7+YO4OX2u5NvaPtE1PBPZp6F63cDsZix3VLxSivTuoK8tBphGWncdXJkHPofF8wcaDOtZPhdVvcQkt7QvJKx2M/fwcCT6g0outb1Ai8qBqm3cMvp0OTgaVwQ5/c3nffcsNlpm0MA4Ort//EwTRLvspezbPYlMt1PDIX/cISXcCKF909/I5jJsFjvqyO0uFhV2SkZ/216KyhrSJ7loVFjUztOR7r2GkPuWt7MW9MIVR8NvUcOcNF5/v/0V8="
section
variable {h : Hash} {seed : BitVec 128} {gd : Item} (r : MRVal) {f : FtsOut} {q : VT × VT} (hf : FMade h seed gd f q) {o : Nat → LayerOut} {w : Nat → VT × VT} (hm : ∀ l < 4, Emitted h seed gd.pos l (o l) (w l))
include hm
proof_archive 1236 "nVNBbtswELz7FXOUUMOInZ6SGkGB9hDA7QcKg6CjlUiHllSRiW0EBXoM+ox+ovc+JS/pkpIsWXUSIBBgkLuzu8OZtVNUVLRBKZ0ShnI8GFzgq3Q/ECl/NPiA9zEfogImnnjchHGZU5jD3BvLiChLJmVhOS7Tj45heIcZLuZY7UdAtcW3SG0Yp5oGy0vQTt44RGFsuk2gOImobiCMg6jh6BfqKp5MR67PWL9A+OnxJ3b8+9ijPsZ1/oWqW0Ocagnq3FUF39XuNFtIV+feSnrG37QecMRekUxefMJ1vuDmXuGe+hm5TzjDWXx4QM1LB7AoUmF1nvELq9Rbw2g/I1rtkdCNTihuXsBB5un5ivjAa2VuX1kDRiCQ6bZA7hdcUi8BI1taSt4TyF8P2xUGcuouTwuT+GlNdaO8XygPXPLdlkY7oVOLreY56pxjf//A3q0s+3F+GQoW2rqGiUiqolxI68YYRscg3rliQ5msm5wq7YP6cgS9n9HjYd2F/XHN4YEcx6KFZmu2b46hpdGa/zbTmHP/C9ja0upXZ2bPtu719k/jtl267X7kAq844enX7xDvlG/DPQuOTAh3dHKGbaPvXrPPhvUT/PnNC6rGjTFNcujXoHbZzuI1braDZmyQ1Zvy9LSrYNVy9A8="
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
proof_archive 2358 "fVVLjtNAEN1zilraYsh8wgISMhKfBZ8wILJEg9Wx225nbHdkdwijERIrBDtuwIYFnIA9R8lJeNXtT5LxjCIlTnXVq+p6r8pGSV3KnEIl0iLIxCVdZTSiM2E+k6f4MaNHdN+nq7Az82MIszJTynz88fKLWZpQSUk0WOqKYtL+wEJO0wtJ3jHdhfNTNryJY0DepdCnCXka8c6xGiTSPAPsEY0mNL+8Q6TER0lKI2BEm29fXCUH+0C2CNp8/0VnwdPnj1+czRwARTJMI9niFEDZrwGA20GZCXQc1N8oG9cdiChii/2RsSFcPvDRA20xVOa3CTJZ7Ba6czucJkbhzq5eZItXhUWgySnwcodW+zWg0t4l0+FFYNtzRPFARomsyHPhHLuVxt++ImfyrHfAtanYd1EBPogrY3Bnq0YNKkTKVRHrLKK3oqxkBEI7CnFYrul9GgeFTMhDd3UuE+EfUAQbU97ZzjskKwv8jao0X5IusssaqFJ6TX2qoHswT66bG3QGl59EaEjeMbV2q3R+q3IXnZkfFzDDfYqL13JFH7xwVbKbjiSzK/AsklJCBHB9rSOAec4bDIn4sbFBC9R27PvEwZ7jYSmMclKuT+mIlW7KFYBHqJ64XsTXuftGxyadZbp14h4sXJpmaHrytIPDHd58/UEVIFC7bU6NxFQvDsieysLYIwWp5O7knAQkLrYx+rxaEuxVgngdoaqVCVS6fxG2VqaUIt8/4eIwWdCixXS3Q+qGVRuJ5OQtL2ar3HHo30TyiGbse1tTHYzHPA27/k1FxXPlD4wGKh3SCX2g/ElqaAglHtLbV8E7n9nnrtNayZKHITRlvWW4T80MqOx8zGMFh0IXLR09g4Xj8U7o7vg07W1xmRD0xKW8PqaiLFMZjW8qxo5xs3JCXmEY/27jl1vc8hoAqY3zAszUxJCq0D4E7t4Jzm9iJ+tllpogjStap9h0amit//6SnhvOv/n5G+UccE2bn384Q+3SLNA50+mmbbg/bUMeio9Z1Xti5T+h3EUebzW+BZfWygh2F/ag7PmfoBjWyLTfmxzYDeWc1ExZRveAhwB+YN9Xt8G7eBuBxydpEZ0MKiWyTK95aHpCxg0jNey4W7TKPJdpojhsQg8pLnXOLEAfuwXWAI6D8U0b/5oJOKEukpKOdwE5Xs27ldLYjF5CdxWsOUKd0mF7qaFHXiXQmmfFhhrtW6oRUv2eNf1LfI/27jJtMxr6kbUT66Px6U7V7WK7NhtIXO+o/w=="
omit hm in
proof_archive 722 "fVJBbtswELznFXOUgECHHpO6hdGiSIDEKJBDD4FBUOJSZCyRAknZ9Qd67m9671P6ki5Fw3BSoOCFmJ2dHS4nGfKBRvg5CZ0ibkB7OXyzyaxdPFD44mBQ7SlYfXxE6/0uoleoxt2T7RH43kw+QsPXNVbQTfITblZoj1dAIG0dodKTTEbEiToWM7pu3pUDgY8CQQ9MmR0sjMXqA2N1AV5gXtDNAUaecBb9/Quz035Q+CpDJMU+GufdLcIBz8pqkf1U7RGKOquo3t7mCaXRyD3BOH6lxXtsxKe79f3mKfs1tklBuled3IN/Z3VGWvdgd7SU81Ce6ahfOv1IvayvcemjYNtLtWV7C6CiHSd4NxzPchuZGqmUiHMrOuk6GsRAOhWBMx3PDzYycZrIKSFj9F1h0HfZJSzFntJnURi86nKyozyFVE+Rhfl/Na+odBl72nBm/PnxE3Hw6dGrJRqCf+MaC0qupKXyeXe+Zg0ubiFZQp4f8j/qhdVo2zVzDpyqnELOwKtYFTSmQHJ8W2FhMaTFWX0KytVf"
proof_archive 2036 "jVXNTtwwEL7zFHNMpChil/YCpRW0PVTa0gq4IRQ5yWRt1rFT2wtLxaFH3oJr+wS991F4ko6dZP/5WWkte/J5ZjzfN7bjqA3WoKcuQ1XokuUSIeIG9sGkTp8wB+/g7Gh0nn2PyfZ5gaknZ2IMBsZl2mgLFWgCHEJ+uwPA2TUCP/Vro6eqtJlQwMEiloSHwVuQmJlKwsUloQ1WQiE8PvyupgokHL6nDGqQ6TWTNAo7cnFaOJOA/+789w9ZAmzq+LluMp9/5GjiY9Rxi5I9yv+9QfQGv7jqF9w8PvyhFP79hYIzNaZziQpciPwO3oDjqCDSrSVOlVYFAkqLULWLmGAZOQCwjRQuE5WFG+E4cBes5NjcwIU/T0a2zsXlAeCMFQ6ihjmeVTcl+B0QSWTVkcukI3TAw2Jnw4SJ02E6WHZsub7p8j2kfPNb0DWO2SJAFSLYBgsfouod0PYW4Ku4G2rYVrpLiSMr24L2DKxU6Ys6c9gMqArjKTPlQciFd6t5cH7ax+ooHqP75L3+RKMzckXTyPMxAz5rKYm7arYKKkhyj/e/IJCRhOmMxntPCdERPNiEsvkYfM284Fr2+UJGNI9TwokSW6JE3YBW8hYuRsK6tMY6Y02DqrwEkjufBZQpmEXr8wp0RlFE0ztaxxtjz4fOnc+CdMySPCkSzhKeJ5wmSCrzuW1jYzinFNoq4nIaz6WbwNxQaF+HsFTaZd6khExAm6xiJNdVl+tn8514B/Nx6VRLQuFsw5JvWIoNy2k6DPTurAFhFyJSa4kF8RJvhwxehgxfhuxtgxCglVj+lMRyOQFSmVfXVzQTuvJW5dVrNlx4/jdVlZZl2LfC3/xeCNbudthbL1QQRttwkfSB9uK1vKM527oKDJdGN9utI2Z9rDh+Jko4wnaftHPRhPuLAkSRReVOdIntfZ/6fobISu2OWTHpn4KrcFnCbngP+pZfPstKz8/rF64z8p/hj9d2wPOyfqlll+qyvTEHC0GtyP4p7a6CBq8BDV8D2lRwf022kGOhymHKxZh/q/zb0fGwxha9eo4Lu/Mf"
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
proof_archive 5209 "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"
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
proof_archive 6384 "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"
end ShrincsGolfCandidate.S2769.PairedVerify
-- Adapted 2026-12-18 by Kasimir from SkelCodec and Bind in Sikloon-btc
-- PR 1008, 95b69c39d6fd, modified 2026-12-16 by PiHiker from matejbester
-- PR 974, 92c84d219cf3.
namespace ShrincsGolfCandidate.S2769.PairedVerify
set_option maxRecDepth 8192
proof_archive 1220 "xVTBbhMxEL3nK97RK0VWUrUcAttDQSgSFSCo2kNVrby7TmzV2Y1sN2ET9Q4/0GsvSMAXwJlPyZcw3g3JJihCnNDuYWzPzHvzZuxcjnBVevfmFZjBAK+Fj8BmZJ1r55vlAG9tOcUg7gAzbmQx9goxmC3nMBF3eiGx+vhls3EpjM7BRncFNOJTihlL/4LsXtTxSpZWTkCuSR24XKPeg6lgGjzDccDcSR9D+XM6G8RIK6KhCy/tTJgkE066EPT0FHZkdvIbUUn7d4DajVMyQvlHhLnOSYoDCCz9recWqwlIsfr0mSq6auHZOa7fnxy/5O/KeePWbRWhzA35yA8iq3vC3V2aGIkEyYZPLrMyl4mbyuwQo6Ug+0z7S3I5Onlyj2XuWp2mdbaOIzCASVo1aYdhRiiNII1cOZFguetmUShtPT0GlCtMQUZYyj8X1lYXrfrSaq3kouYTo0ebP7+DKiF0UwMGDVp4yULa8gbCQ9bHSswkhiHj8KLHMyWz26S8JU6EnK19GolWj1/pH/J+F0N+xPurx2+NRR/ZnT+hvNAGiw2Y05MpysJUuG7qq5vRhR4lhRyT46YbZ7rIeVt7ElzuNaWBIKr/qy8kGdvnGPH+lqYea58Yf5DgHh+m8l2EqCa2TLfRwUzrUaB7G/jkrnkGUvTq7Wb4KY6ShR7RAWObZ0GFm19NJlg9/IBKo4h7KwoXhp5tbx5xTKPOLw=="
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
proof_archive 1861 "nVTBTttAEL3zFXO0pWAlaaiqlCBRKsQBCBWoPVQtWuwxdrXxmt11EK167bm3Hrm239E/4Us6s7t2EgQB1VKU8Xr3zZs3byfDHFIhpYFIwhiOhY1hPIEyBwkT6IMtsILB1ghQGoTC7rm9ciPjc6qp7LpzL/ovu3MK88U5io8gMogZnX1T2veYwmD4KmYwqxE7RJhqkUrcU7MaDoQpTmvaGR2WxnYpM7UBINGCMHD34ycYvCLsvKmghMkOFO8a1DcQXZcaDxx9CDlKYAIxJfUCyBj6BFU3GmmJOU5zDrhI+hZ9UWW1WxnKE8euDiPmVMCi/mhO0enWaD85ExcSmf5uass5lTMhYEc70aK6JPzCHhJonMxEDcw1Za4rOyKtrmlLcl1mtoA07KUcqc9OCCjyo04ymXc8HHl6W+gUMVfWWikqZUxsYJ20KkP4+yuwX1VZ85ujFhbmTnWd6KYiMqdpgTNM9pXMEpFlGo1p6cW0ySoqwVih7ZSd4on6T6b8ip38BKeUNTDvsaUceecoL7mkpM5XHz8taTHH55kqEqEpMK1tqargpCc0WSgTPyZNqpwUwd6OiM8cvsv7BqWWsUNDIxd9JKCW5GQCRs2cfDG75njVptI4V5xolSW5sT3KkeRS2KN20VSZl0jVWB2KG9QQ1VT6wdmJMvGyea/Liu2LElNL12JJprbWKFs1FcUMOG2sNzjXWAsyK4kiGluccCwpXyKpwF13iyhLUotSt5K5zWtvhrvFgUxyifYtrVDffXjvlpSwCQP6Zabd2fdq3d3+7vccuWTYo6whHvSgoo7yRW+J3d3+8UOqsSszkf8emIzDbsCRCn68eSp0NF0ajIX9QOc2+XgK2x5dBgwP0Q9O5kn5qI/HsE9tGlEcHM2v0fDzy1Hs0jzgPcqhNM5a5HO8+j9wdz9aeksJSIzIXQF+np7DYUB4IL+2fh7z86yZ7ATQuewqdo3ger+FNn4nd3EoqQNcZrno7n0fTUIbJcUEe3FDTMrKop4LeZ4Kg9y+7dc7LuE/"
end ShrincsGolfCandidate.S2769.PairedVerify.NewRow
