import ShrincsGolfCandidate.Caps2833.Signer.CapturePrivateFrame
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafPrivateDigit

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
open private nextRegion from ShrincsGolfCandidate.Caps2833.Signer.CapturePath
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem path_frame (s t:MachineState) (p:s.pc=0x2410#64) (l lf tree:Nat) (ch:Fin 23) (w:CaptureWork s l lf tree ch)
    (i:Fin 23552) (src:SeedLoad.Source s i) (n:Nat)
    (body:∀a,Outside a→¬region ch 1 n a→t.getMem a=(startCapture s).getMem a)
    (x:Word) (hx:Outside x) (no:¬region ch 0 (n+1) x) : t.getMem x=s.getMem x :=by
  obtain ⟨first,tail⟩:=not_or.mp (fun h=>no ((nextRegion _ _ _ _).2 h))
  exact (body x hx tail).trans (initial_memory s p l lf tree ch w i src x hx (fun j eq=>first ⟨j,eq⟩))

theorem above (ch:Fin 23) (n:Nat) (sm:n≤70) (x:Word) (h:Chain.sp.toNat≤x.toNat) :
    ¬region ch 0 n x :=by
  rintro ⟨j,hj,b,rfl⟩
  have within:0+j<70:=by omega
  have cle: (location ch (0+j) b).toNat<Chain.sp.toNat:=(tap_span ch (0+j) ch.isLt within b).2
  omega

theorem stored_congr {s t:MachineState} (ch:Fin 23) (d:Nat) (xs:List Nat) (bound:d+xs.length≤70)
    (agree:∀(i:Fin 70)(a:Fin 3),t.getMem (location ch i a)=s.getMem (location ch i a))
    (h:stored s ch d xs) : stored t ch d xs :=by
  induction xs generalizing d with
  | nil=>trivial
  | cons x xs ih=>
    have lim:d<70:=by simp at bound;omega
    let j:Fin 70:=⟨d,lim⟩
    have q0:t.getMem (tap ch d)=s.getMem (tap ch d):=by simpa [location,j] using agree j 0
    have q1:t.getMem (tap ch d+8)=s.getMem (tap ch d+8):=agree j 1
    have q2:t.getMem (tap ch d+16)=s.getMem (tap ch d+16):=agree j 2
    exact ⟨by unfold atNode;rw [q0,q1,q2];exact h.1,ih (d+1) (by simp at bound;omega) h.2⟩

theorem prefix_transport {s t:MachineState} {xs:List Nat} {n l lf tree:Nat}
    (prior:LeafPrefix.State s xs n l lf tree)
    (frame:∀a,Outside a→Chain.sp.toNat≤a.toNat→t.getMem a=s.getMem a) :
    LeafPrefix.State t xs n l lf tree:=by
  refine ⟨prior.bounds,prior.canonical,(frame _ (by unfold Outside;decide) (by decide)).trans prior.header,?_,?_,
    (frame _ (by unfold Outside;decide) (by decide)).trans prior.transposed⟩
  · intro j
    let k:Fin 23:=⟨j.val,by have :=j.isLt;have :=prior.bounds;omega⟩
    have low:∀ k:Fin 23, (Outside (DigitStore.slot k 1) ∧ Chain.sp.toNat≤(DigitStore.slot k 1).toNat) ∧
        (Outside (DigitStore.slot k 2) ∧ Chain.sp.toNat≤(DigitStore.slot k 2).toNat):=by
      unfold Outside DigitStore.slot;decide +kernel
    exact ⟨(frame _ (low k).1.1 (low k).1.2).trans (prior.nodes j).1,(frame _ (low k).2.1 (low k).2.2).trans (prior.nodes j).2⟩
  · intro j late
    have ok : ∀j:Fin 47, Outside (LeafHash.src+BitVec.ofNat 64 (8*j.val)) ∧ Chain.sp.toNat≤(LeafHash.src+BitVec.ofNat 64 (8*j.val)).toNat :=
      by unfold Outside;decide +kernel
    exact (frame _ (ok j).1 (ok j).2).trans (prior.padding j late)

#check stored_congr
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
