import ShrincsGolfCandidate.BigRung.M.Main.SignLSearch

namespace ShrincsGolfCandidate.BigRung.M.Main.Layers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches)

def searchProg (i : Fin LAYERS) (q : ℕ) (msg : BitVec 128) :=
  search (layerInput i q msg) (decodeDigits (frozen.layer i)) 0 (2 ^ (frozen.layer i).ctrBits)

private theorem try_bounds (H : Hash) (i : Fin LAYERS) (q : BitVec 40) (msg : BitVec 128) (n : ℕ) :
    LSearch.K H i q msg n ≤ 200 ∧ LSearch.C H i q msg n ≤ 472 := by
  have par : ∀ j : Fin LAYERS, (layer j).split ≤ 12 ∧ (layer j).chains ≤ 24 := by decide
  obtain ⟨hs, hc⟩ := par i
  unfold LSearch.K LSearch.C LSearch.dSteps LSearch.dCycles
  dsimp only
  constructor <;> (repeat' split) <;> omega

private theorem sum_bound {f : ℕ → ℕ} (cap n : ℕ) (h : ∀ j, f j ≤ cap) :
    (∑ j ∈ Finset.range n, f j) ≤ n * cap := by
  simpa using Finset.sum_le_sum (s := Finset.range n) (fun j _ => h j)

theorem search_bounded {image : Image} (B : LSearch.Blocks image) (H : Hash) (i : Fin LAYERS)
    (q : ℕ) (msg : BitVec 128) (s : MachineState) (hs : LSearch.Pre i (BitVec.ofNat 40 q) msg s)
    (pc : s.pc = B.entry + 356) (ctr : s.getReg .x18 = 0) :
    let p := searchProg i q msg
    ∃ t k c, Reaches H image s t k c (qtrace H p) ∧ k ≤ LAYER_CUTOFF * 200 + 4 ∧
      c ≤ LAYER_CUTOFF * 472 + 4 ∧
      ((eval H p = none ∧ LSearch.Fail (image := image) t) ∨
       ∃ n digits, eval H p = some (n, digits) ∧ n < LAYER_CUTOFF ∧
         digits.length = (layer i).chains ∧
         (∀ j < (layer i).chains, digits.getD j 0 < (layer i).radix) ∧
         (∀ j < (layer i).chains, t.getByte (M.Dig.DECODE.xdAddr j) = BitVec.ofNat 8 (digits.getD j 0)) ∧
         LSearch.Ok B H i (BitVec.ofNat 40 q) msg s n t) := by
  intro p
  have hN : 2 ^ (frozen.layer i).ctrBits = LAYER_CUTOFF := by rw [layer_cutoff_eq i, frozen_layer]; rfl
  have hacc : ∀ j, decodeDigits (frozen.layer i) (H (layerInput i q msg j)) =
      if LayerAccept (layer i) (H (LSearch.inp i (BitVec.ofNat 40 q) msg j)) then
        some ((List.range (layer i).chains).map (layerDigit (layer i) (H (LSearch.inp i (BitVec.ofNat 40 q) msg j))))
      else none := fun j => LSearch.spec_acc i _
  have hhead : LSearch.Head B s 0 s := ⟨pc, ctr, Nat.zero_le _, fun _ _ => rfl, fun _ _ => rfl⟩
  have hk := fun n => sum_bound 200 n (fun j => (try_bounds H i (BitVec.ofNat 40 q) msg j).1)
  have hc := fun n => sum_bound 472 n (fun j => (try_bounds H i (BitVec.ofNat 40 q) msg j).2)
  rcases LSearch.run B H i (BitVec.ofNat 40 q) msg s hs s hhead with
      ⟨hrej, t, rt, ht⟩ | ⟨n, hn, hA, hrej, t, rt, ht⟩
  · obtain ⟨ev, tr⟩ := Search.spec_none H (layerInput i q msg) (decodeDigits (frozen.layer i))
        (2 ^ (frozen.layer i).ctrBits) (fun j hj => by rw [hacc, if_neg (hrej j (by omega))])
    exact ⟨t, _, _, rt.of_eq rfl rfl (by change _ = qtrace H (search ..); rw [tr, hN]; rfl),
      Nat.add_le_add_right (hk _) 4, Nat.add_le_add_right (hc _) 4, Or.inl ⟨ev, ht⟩⟩
  · obtain ⟨ev, tr⟩ := Search.spec_some H (layerInput i q msg) (decodeDigits (frozen.layer i))
        (2 ^ (frozen.layer i).ctrBits) n (by omega) _ (by rw [hacc, if_pos hA])
        (fun j hj => by rw [hacc, if_neg (hrej j hj)])
    refine ⟨t, _, _, rt.of_eq rfl rfl (by change _ = qtrace H (search ..); rw [tr]; rfl),
      by have := hk (n+1); omega, by have := hc (n+1); omega, Or.inr ⟨n, _, ev, hn, by simp, ?_, ?_, ht⟩⟩
    · intro j hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some, layerDigit]
      split <;> exact Nat.mod_lt _ (frozen_layer_ok i).1
    · intro j hj
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
        Option.map_some, Option.getD_some] using ht.digits j hj

end ShrincsGolfCandidate.BigRung.M.Main.Layers

#print axioms ShrincsGolfCandidate.BigRung.M.Main.Layers.search_bounded
