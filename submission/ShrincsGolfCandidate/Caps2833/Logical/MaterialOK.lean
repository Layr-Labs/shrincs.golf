import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.Logical.Digits

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf F5Caps2833
set_option autoImplicit false
set_option maxHeartbeats 1500000

private def legal (r : Bool) (i : Fin 172) (s : Segment) : Prop := match s with
 | .forest j=>j<52+r.toNat ∧ (i.val<136 ↔ j<50)
 | .chain l j=>i.val<136 ∧ l<4 ∧ j<(params r l).len
 | .outer l j => (¬ i.val < 136) ∧ (l < 4) ∧ (j < (params r l).height - 1)
private instance (r : Bool) (i : Fin 172) (s : Segment) : Decidable (legal r i s) := by cases s <;> unfold legal <;> infer_instance
private theorem all_slots : ∀r : Bool, ∀i : Fin 172, legal r i (locate r i.val) := by decide +kernel

private theorem entry_lt (vs : List Nat) (i n : Nat) (hn : 0<n) (bounded : ∀v∈vs,v<n) :
  (vs[i]?).getD 0<n := by
  cases e : vs[i]? with
  | none=>exact hn
  | some v=>exact bounded v (List.mem_of_getElem? e)

/-- The signer’s flattened forest, WOTS chains and authentication nodes respect the
172 heterogeneous physical alphabets, including all route-dependent cut points. -/
theorem nodes_valid (p : Position) (r : Bool) (hr : r=route p) (salt : Nat)
   (f : Fin (52+r.toNat)→Nat) (hf : ∀j,f j < if j.val<50 then ChainSize else MerkleSize)
   (t : HT) (hs : ∀l : Fin 4,OpeningOK (route p) l (t.atLayer l.val)) (i : Fin 172) :
   (material r salt f t).nodes i < Wire.radix * (Wire.nodeFactor i * Wire.nodeBase) := by
  have v:=all_slots r i
  cases loc : locate r i.val with
  | forest j=>
    rw [loc] at v
    obtain ⟨hb,agree⟩:=v
    have bound:=hf ⟨j,hb⟩
    by_cases small : i.val<136
    · have h:=agree.mp small
      simpa [material,loc,Wire.atN,hb,Wire.nodeFactor,small,h,ChainSize,Wire.radix,Wire.nodeBase] using bound
    · have h:=mt agree.mpr small
      simpa [material,loc,Wire.atN,hb,Wire.nodeFactor,small,h,MerkleSize,Wire.radix,Wire.nodeBase] using bound
  | chain l j=>
    rw [loc] at v;obtain ⟨small,hl,_⟩:=v
    have lim := (hs ⟨l,hl⟩).chainBound
    simpa [material,loc,Wire.nodeFactor,small,ChainSize,Wire.radix,Wire.nodeBase] using
        (entry_lt _ j ChainSize (by decide) lim)
  | outer l j=>
    rw [loc] at v;obtain ⟨big,hl,_⟩:=v
    have lim := (hs ⟨l,hl⟩).outerBound
    simpa [material,loc,Wire.nodeFactor,big,MerkleSize,Wire.radix,Wire.nodeBase] using
        (entry_lt _ j MerkleSize (by decide) lim)

theorem q_cap (r : Bool) (i : Fin 4) :
   (MerkleSize+(params r (reverseFour i).val).divisor-1)/(params r (reverseFour i).val).divisor=Wire.qCap r i := by
    cases r <;> fin_cases i <;> decide +kernel

theorem budget_sum (r : Bool) (salt : Nat) (f : Fin (52+r.toNat)→Nat) (t : HT) (p : Position)
   (hr : r=route p) (bu : coarse p 0 t.o0+coarse p 1 t.o1+coarse p 2 t.o2+coarse p 3 t.o3≤182) :
   Wire.Simplex.sum4 (Wire.coarse r (material r salt f t))≤182 := by
  cases r with
  | false=>
    change t.o3.counter/27579+t.o2.counter/30030+t.o1.counter/37054+t.o0.counter/37054≤182
    simp [coarse,←hr,params] at bu;omega
  | true=>
    change t.o3.counter/35608+t.o2.counter/31948+t.o1.counter/38716+t.o0.counter/34042≤182
    simp [coarse,←hr,params] at bu;omega

theorem material_valid (h : Hash) (sk : SecretKey) (p : Position) (r : Bool) (hr : r=route p) (salt : Nat)
   (saltB : salt<ChainSize) (f : Fin (52+r.toNat)→Nat) (hf : ∀ j,f j < if j.val<50 then ChainSize else MerkleSize)
   (child : Dig) (t : HT) (ok : htSign h sk p child=some t) : Wire.Valid r (material r salt f t) := by
  have hs:=all_openingsOK h sk p child t ok
  refine ⟨nodes_valid p r hr salt f hf t hs,?_,saltB,?_⟩
  · intro j
    have e:=(hs (reverseFour j)).quotBound
    rw [←hr] at e;exact e.trans_eq (q_cap r j)
  · exact budget_sum r salt f t p hr (htSign_hits h (start h sk) p child t ok).budget

#print axioms material_valid
end ShrincsGolfCandidate.Caps2833.Logical
