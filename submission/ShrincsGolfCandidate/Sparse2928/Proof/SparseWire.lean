import ShrincsGolfCandidate.V3.Requests

namespace ShrincsGolfCandidate.Sparse2928.Wire
open ShrincsGolf ShrincsGolfCandidate.V3.Requests
set_option exponentiation.threshold 30000
set_option maxRecDepth 12000

abbrev Signature := Bytes 2928

def cut (lo hi : Nat) : BitVec (hi+lo) ≃ BitVec lo × BitVec hi where
  toFun x := (x.extractLsb' 0 lo,x.extractLsb' lo hi)
  invFun p := p.2 ++ p.1
  left_inv _ := BitVec.extractLsb'_append_extractLsb'
  right_inv _ := Prod.ext BitVec.extractLsb'_append_eq_right BitVec.extractLsb'_append_eq_left

structure Parts where
  nonce : BitVec 128
  lows : BitVec 23040
  highs : BitVec 138
  forest : BitVec 25
  ht0 : BitVec 23
  ht1 : BitVec 23
  ht2 : BitVec 23
  ht3 : BitVec 22

def tailSlices : BitVec 256 ≃ BitVec 138 × BitVec 25 × BitVec 23 × BitVec 23 × BitVec 23 × BitVec 22 × BitVec 2 :=
  (cut 138 118).trans <| Equiv.prodCongr (Equiv.refl _) <|
  (cut 25 93).trans <| Equiv.prodCongr (Equiv.refl _) <|
  (cut 23 70).trans <| Equiv.prodCongr (Equiv.refl _) <|
  (cut 23 47).trans <| Equiv.prodCongr (Equiv.refl _) <|
  (cut 23 24).trans <| Equiv.prodCongr (Equiv.refl _) (cut 22 2)

def slices : Signature ≃ BitVec 128 × BitVec 23040 × BitVec 138 × BitVec 25 ×
    BitVec 23 × BitVec 23 × BitVec 23 × BitVec 22 × BitVec 2 :=
  (cut 128 23296).trans <| Equiv.prodCongr (Equiv.refl _) <|
  (cut 23040 256).trans <| Equiv.prodCongr (Equiv.refl _) tailSlices

def view : Signature ≃ Parts × BitVec 2 where
  toFun w := let (n,l,b,f,h0,h1,h2,h3,p) := slices w
             (⟨n,l,b,f,h0,h1,h2,h3⟩,p)
  invFun v := slices.symm (v.1.nonce,v.1.lows,v.1.highs,v.1.forest,
    v.1.ht0,v.1.ht1,v.1.ht2,v.1.ht3,v.2)
  left_inv w := by
    obtain ⟨⟨n,l,b,f,h0,h1,h2,h3,p⟩,rfl⟩ := slices.symm.surjective w
    simp only [Equiv.apply_symm_apply]
  right_inv v := by rcases v with ⟨⟨n,l,b,f,h0,h1,h2,h3⟩,p⟩; simp only [Equiv.apply_symm_apply]

def pack (p : Parts) : Signature := view.symm (p,0)

def decode (w : Signature) : Option Parts :=
  if (view w).2=0 then some (view w).1 else none

theorem decode_pack (p : Parts) : decode (pack p)=some p := by
  simp [decode,pack]

theorem pack_of_decode {w : Signature} {p : Parts} (h : decode w=some p) : pack p=w := by
  obtain ⟨⟨q,pad⟩,rfl⟩ := view.symm.surjective w
  simp only [decode,Equiv.apply_symm_apply] at h
  split at h
  next z => cases h; subst pad; rfl
  next _ => contradiction

theorem pack_injective : Function.Injective pack :=
  fun a b h => Option.some.inj ((decode_pack a).symm.trans ((congrArg decode h).trans (decode_pack b)))

theorem pad_eq (w : Signature) : (view w).2=w.extractLsb' 23422 2 := by
  change ((((((((w.extractLsb' 128 23296).extractLsb' 23040 256).extractLsb' 138 118).extractLsb' 25 93).extractLsb' 23 70).extractLsb' 23 47).extractLsb' 23 24).extractLsb' 22 2) = _
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  interval_cases k <;> simp [BitVec.getLsbD_extractLsb']

theorem decode_none_iff (w : Signature) : decode w=none ↔ w.extractLsb' 23422 2≠0 := by
  rw [← pad_eq]; unfold decode; split <;> simp_all

/-- Slot for a transmitted high bit, in wire order. -/
def slot (j : Fin 138) : Fin 180 :=
  ⟨if j.val<54 then j.val else if j.val<75 then j.val+6 else if j.val<96 then j.val+15
   else if j.val<118 then j.val+24 else j.val+34,by split_ifs <;> omega⟩

/-- The initial six forest siblings and all four Merkle paths have implicit zero high bits. -/
def lane (i : Fin 180) : Option (Fin 138) :=
  if h : i.val<54 then some ⟨i.val,by omega⟩
  else if h : (60 ≤ (i.val : Nat)) ∧ (i.val < 81) then some ⟨i.val-6,by have := h.2; omega⟩
  else if h : (90 ≤ (i.val : Nat)) ∧ (i.val < 111) then some ⟨i.val-15,by have := h.2; omega⟩
  else if h : (120 ≤ (i.val : Nat)) ∧ (i.val < 142) then some ⟨i.val-24,by have := h.2; omega⟩
  else if h : (152 ≤ (i.val : Nat)) ∧ (i.val < 172) then some ⟨i.val-34,by have := h.2; omega⟩
  else none

theorem lane_slot (j : Fin 138) : lane (slot j)=some j := by
  revert j; decide

theorem slot_lane (i : Fin 180) : (lane i).map slot = (lane i).map (fun _ => i) := by
  revert i; decide

def Parts.node (p : Parts) (i : Fin 180) : Node129 :=
  (p.lows.extractLsb' (128*i.val) 64,p.lows.extractLsb' (128*i.val+64) 64,
    match lane i with | none => 0 | some j => p.highs.extractLsb' j.val 1)

theorem narrow_node (p : Parts) (i : Fin 180) (h : lane i=none) : (p.node i).2.2=0 := by
  simp [Parts.node,h]

end ShrincsGolfCandidate.Sparse2928.Wire
#print axioms ShrincsGolfCandidate.Sparse2928.Wire.pack_of_decode
