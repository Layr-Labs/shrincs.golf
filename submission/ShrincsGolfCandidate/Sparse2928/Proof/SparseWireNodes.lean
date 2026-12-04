import ShrincsGolfCandidate.Sparse2928.Proof.SparseWire

namespace ShrincsGolfCandidate.Sparse2928.Wire
open ShrincsGolf ShrincsGolfCandidate.V3.Requests
set_option maxHeartbeats 500000

def fromBits {n : Nat} (f : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_fromBits {n : Nat} (f : Fin n → Bool) (k : Nat) (hk : k<n) :
    (fromBits f).getLsbD k=f ⟨k,hk⟩ := by
  simp only [fromBits,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dif_pos hk,Option.getD_some]

def lowBits (nodes : Fin 180 → Node129) (k : Fin 23040) : Bool :=
  let n := nodes ⟨k.val/128,by omega⟩
  if k.val%128 < 64 then n.1.getLsbD (k.val%128) else n.2.1.getLsbD (k.val%128-64)

def highBits (nodes : Fin 180 → Node129) (k : Fin 138) : Bool :=
  (nodes (slot k)).2.2.getLsbD 0

structure Decoded where
  nonce : BitVec 128
  nodes : Fin 180 → Node129
  canonical : ∀ i, lane i=none → (nodes i).2.2=0
  forest : BitVec 25
  ht0 : BitVec 23
  ht1 : BitVec 23
  ht2 : BitVec 23
  ht3 : BitVec 22

def nodesToParts (p : Decoded) : Parts :=
  ⟨p.nonce,fromBits (lowBits p.nodes),fromBits (highBits p.nodes),p.forest,p.ht0,p.ht1,p.ht2,p.ht3⟩

def partsToNodes (p : Parts) : Decoded :=
  ⟨p.nonce,p.node,narrow_node p,p.forest,p.ht0,p.ht1,p.ht2,p.ht3⟩

theorem restored_node (p : Decoded) (i : Fin 180) : (nodesToParts p).node i=p.nodes i := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    change ((fromBits (lowBits p.nodes)).extractLsb' (128*i.val) 64).getLsbD k=_
    rw [BitVec.getLsbD_extractLsb'];simp only [hk,decide_true,Bool.true_and]
    rw [bit_fromBits _ _ (by omega)]
    unfold lowBits
    have j : (⟨(128*i.val+k)/128,by omega⟩ : Fin 180)=i := Fin.ext (by dsimp;omega)
    dsimp only; rw [j,show (128*i.val+k)%128=k by omega,if_pos hk]
  · apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      change ((fromBits (lowBits p.nodes)).extractLsb' (128*i.val+64) 64).getLsbD k=_
      rw [BitVec.getLsbD_extractLsb'];simp only [hk,decide_true,Bool.true_and]
      rw [bit_fromBits _ _ (by omega)]
      unfold lowBits
      have j : (⟨(128*i.val+64+k)/128,by omega⟩ : Fin 180)=i := Fin.ext (by dsimp;omega)
      dsimp only; rw [j,show (128*i.val+64+k)%128=64+k by omega,if_neg (by omega),show 64+k-64=k by omega]
    · cases e : lane i with
      | none => simpa [Parts.node,nodesToParts,e] using (p.canonical i e).symm
      | some j =>
        have eq:=slot_lane i
        simp only [e,Option.map_some,Option.some.injEq] at eq
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        have kz : k=0 := by omega
        subst k
        simp only [Parts.node,nodesToParts,e,BitVec.getLsbD_extractLsb',Nat.zero_lt_succ,decide_true,
          Bool.true_and,Nat.add_zero,bit_fromBits _ _ j.isLt,highBits,eq]

theorem parts_restored (p : Parts) : nodesToParts (partsToNodes p)=p := by
  have l : fromBits (lowBits p.node) = p.lows := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [bit_fromBits _ _ hk]
    dsimp only [lowBits]
    split
    next h =>
      change (p.lows.extractLsb' (128*(k/128)) 64).getLsbD (k%128)=_
      rw [BitVec.getLsbD_extractLsb'];simp only [h,decide_true,Bool.true_and]
      congr 1; omega
    next h =>
      change (p.lows.extractLsb' (128*(k/128)+64) 64).getLsbD (k%128-64)=_
      rw [BitVec.getLsbD_extractLsb'];simp only [show k%128-64<64 by omega,decide_true,Bool.true_and]
      congr 1; omega
  have b : fromBits (highBits p.node)=p.highs := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [bit_fromBits _ _ hk]
    simp only [highBits,Parts.node,lane_slot,BitVec.getLsbD_extractLsb',Nat.zero_lt_succ,
      decide_true,Bool.true_and,Nat.add_zero]
  cases p
  unfold nodesToParts partsToNodes
  simp only at l b ⊢
  rw [l,b]

theorem nodes_restored (p : Decoded) : partsToNodes (nodesToParts p)=p := by
  have e:=funext (restored_node p)
  cases p
  simp only [partsToNodes,nodesToParts] at e ⊢
  congr

def encodeNodes (p : Decoded) : Signature := pack (nodesToParts p)

def decodeNodes (w : Signature) : Option Decoded := (decode w).map partsToNodes

theorem decode_encode_nodes (p : Decoded) : decodeNodes (encodeNodes p)=some p := by
  simp only [decodeNodes,encodeNodes,decode_pack,Option.map_some,nodes_restored]

theorem encode_of_decode_nodes {w : Signature} {p : Decoded} (h : decodeNodes w=some p) : encodeNodes p=w := by
  unfold decodeNodes at h
  cases e : decode w with
  | none => rw [e] at h; contradiction
  | some q =>
    rw [e] at h; injection h with eq
    subst p
    rw [encodeNodes,parts_restored,pack_of_decode e]

end ShrincsGolfCandidate.Sparse2928.Wire
#print axioms ShrincsGolfCandidate.Sparse2928.Wire.decode_encode_nodes
#print axioms ShrincsGolfCandidate.Sparse2928.Wire.encode_of_decode_nodes
