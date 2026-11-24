import ShrincsGolfCandidate.ShrincsSignWotsSignatureElement
import ShrincsGolfCandidate.ShrincsSignatureMemory
/-! All 35 compiled WOTS iterations yield the reference vector in signature memory. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsSignatureLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignWotsSignatureElement (Context signature)
open ShrincsSignWotsInvariant (Invariant)
open ShrincsSignWotsIteration (result)
open ShrincsSignWotsLoop (run)
open ShrincsForsAuthRoot (inputNode)
set_option maxRecDepth 65536
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def Prefix (hash : Hash) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (msg sk : ShrincsSha2.Node)
    (base i : Nat) (s : MachineState) : Prop := ∀ k : Fin 35, k.val < i → ShrincsBytes.unpack (inputNode s base k.val) =
      (signature hash layer tree leaf msg sk)[k.val]'k.isLt

theorem prior (hash : Hash) (s : MachineState) (i k : Fin 35) (hk : k.val < i.val) (hs : Invariant i.val s)
    (base : Nat) (hb : base+560 ≤ 6000) (hptr : s.getReg .x21 = BitVec.ofNat 64 base) :
    inputNode (result hash s i (hs.digits i)) base k.val = inputNode s base k.val := by
  have atWord (v : Nat) (hv : v < base+16*i.val) :
      (result hash s i (hs.digits i)).getMem (BitVec.ofNat 64 v) = s.getMem (BitVec.ofNat 64 v) := by
    have hi := i.isLt
    have he : (BitVec.ofNat 64 v).toNat = v := Nat.mod_eq_of_lt (by omega)
    exact ShrincsSignWotsInputMemory.iteration hash s i (hs.digits i) hs base hptr hb _ (by rw [he]; omega) (Or.inl (he.trans_lt hv))
  unfold inputNode
  rw [atWord (base+16*k.val+8) (by omega),atWord (base+16*k.val) (by omega)]

theorem run_succ_state (hash : Hash) (n i : Nat) (s : MachineState) (hi : i < 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i))).toNat ≤ 15) :
    (run hash (n+1) i s).state = (run hash n (i+1) (result hash s ⟨i,hi⟩ hd)).state := by
  simp only [run,dif_pos hi,Fin.val_mk,dif_pos hd]

theorem loop (hash : Hash) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9) (msg sk : ShrincsSha2.Node)
    (base : Nat) (hlo : 224 ≤ base) (hhi : base+560 ≤ 6000) (n i : Nat) (bound : i+n ≤ 35)
    (s : MachineState) (hs : Invariant i s) (hc : Context layer tree leaf msg sk base s)
    (hp : Prefix hash layer tree leaf msg sk base i s) : Prefix hash layer tree leaf msg sk base (i+n) (run hash n i s).state := by
  induction n generalizing i s with
  | zero => simpa only [run,Nat.add_zero] using hp
  | succ n ih =>
    have hi : i < 35 := by omega
    let j : Fin 35 := ⟨i,hi⟩
    let t := result hash s j (hs.digits j)
    have hnext : Prefix hash layer tree leaf msg sk base (i+1) t := by
      intro k hk
      by_cases h : k.val < i
      · exact (congrArg ShrincsBytes.unpack (prior hash s j k h hs base hhi hc.pointer)).trans (hp k h)
      · have he : k = j := Fin.ext (show k.val = i by omega)
        subst k
        exact ShrincsSignWotsSignatureElement.element hash layer tree leaf msg sk base s j hs hc
    have hn := ih (i+1) (by omega) t (ShrincsSignWotsInvariant.next hash s j (hs.digits j) hs)
      (ShrincsSignWotsSignatureElement.next hash layer tree leaf msg sk base hlo hhi s j hs hc) hnext
    rw [run_succ_state hash n i s hi (hs.digits j), show i+(n+1) = (i+1)+n by omega]
    exact hn

theorem wots (hash : Hash) (l : Fin 5) (layer : BitVec 3) (tree : BitVec 36) (leaf : BitVec 9)
    (msg sk : ShrincsSha2.Node) (s : MachineState) (hs : Invariant 0 s) (hc : Context layer tree leaf msg sk (2480+704*l.val) s) :
    (ShrincsSignatureMemory.xmss (run hash 35 0 s).state l).wots = signature hash layer tree leaf msg sk := by
  have h := loop hash layer tree leaf msg sk (2480+704*l.val) (by omega) (by have := l.isLt; omega) 35 0 (by decide)
    s hs hc (fun _ h => (Nat.not_lt_zero _ h).elim)
  apply Vector.ext
  intro k hk
  simpa only [ShrincsSignatureMemory.xmss,Vector.getElem_ofFn] using h ⟨k,hk⟩ hk
end ShrincsGolfCandidate.ShrincsSignWotsSignatureLoop
#print axioms ShrincsGolfCandidate.ShrincsSignWotsSignatureLoop.wots
