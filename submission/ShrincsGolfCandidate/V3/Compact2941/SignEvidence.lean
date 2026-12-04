import ShrincsGolfCandidate.V3.Compact2941.Views
import ShrincsGolfCandidate.V3.Compact2941.SignFields
import ShrincsGolfCandidate.V3.SignCommon
namespace ShrincsGolfCandidate.V3.Compact2941.SignMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3.SignCommon
set_option maxHeartbeats 600000

private theorem widen {n m : Nat} (a : BitVec n) (h : n=m) :
    (a.cast h).setWidth 64 = a.setWidth 64 := by cases h;rfl
private theorem topLow {n m : Nat} {x : BitVec (n+m)} {a : BitVec n} {b : BitVec m}
    (h : x = a ++ b) : (x.extractLsb' 0 m).setWidth 64 = b.setWidth 64 := by
  rw [h,BitVec.extractLsb'_append_eq_right]
private theorem topHigh {n m : Nat} {x : BitVec (n+m)} {a : BitVec n} {b : BitVec m}
    (h : x = a ++ b) : (x.extractLsb' m n).setWidth 64 = a.setWidth 64 := by
  rw [h,BitVec.extractLsb'_append_eq_left]
private theorem ctrWord {n : Nat} {p t : BitVec n} {m : Word}
    (small : n≤64) (h : p=t) (hw : m=t.setWidth 64) : m.toNat=p.toNat := by
  rw [hw,h,BitVec.toNat_setWidth_of_le small]

private theorem counter0 (sig : Spec.Sig) : (Wire.longView (Spec.encodeSig sig)).c0 =
    (sig.ht 0).ctr :=
  (Views.c0 (Spec.encodeSig sig)).trans (congrArg (fun x : Spec.Sig => (x.ht 0).ctr) (Spec.decodeSig_encodeSig sig))
private theorem counter1 (sig : Spec.Sig) : (Wire.longView (Spec.encodeSig sig)).c1 =
    (sig.ht 1).ctr :=
  (Views.c1 (Spec.encodeSig sig)).trans (congrArg (fun x : Spec.Sig => (x.ht 1).ctr) (Spec.decodeSig_encodeSig sig))
private theorem counter2 (sig : Spec.Sig) : (Wire.longView (Spec.encodeSig sig)).c2 =
    (sig.ht 2).ctr :=
  (Views.c2 (Spec.encodeSig sig)).trans (congrArg (fun x : Spec.Sig => (x.ht 2).ctr) (Spec.decodeSig_encodeSig sig))
private theorem counter3 (sig : Spec.Sig) : (Wire.longView (Spec.encodeSig sig)).c3 =
    (sig.ht 3).ctr :=
  (Views.c3 (Spec.encodeSig sig)).trans (congrArg (fun x : Spec.Sig => (x.ht 3).ctr) (Spec.decodeSig_encodeSig sig))
private theorem fcounter (sig : Spec.Sig) : (Wire.longView (Spec.encodeSig sig)).f=sig.ctrFts :=
  (Views.fts _).trans (congrArg Spec.Sig.ctrFts (Spec.decodeSig_encodeSig sig))

theorem fieldsOfSaved (s : MachineState) (sig : Spec.Sig)
    (f : MemWord s 0x2400 (sig.ctrFts.setWidth 64))
    (bgs : MemWord s 0x2408 ((Spec.sigFtsTop sig).setWidth 64))
    (tops : ∀ l : Fin 4, MemWord s (0x2410+8*l.val) ((Spec.sigWotsTop sig l).setWidth 64))
    (counters : ∀ l : Fin 4, MemWord s (0x23e0+8*l.val) ((sig.ht l).ctr.setWidth 64)) :
    Fields s (Wire.longView (Spec.encodeSig sig)) :=
  ⟨(tops 0).trans (((topLow (Views.top02 sig)).trans (widen _ _)).symm),
   (tops 2).trans (((topHigh (Views.top02 sig)).trans (widen _ _)).symm),
   (tops 1).trans (((topLow (Views.top13 sig)).trans (widen _ _)).symm),
   (tops 3).trans (((topHigh (Views.top13 sig)).trans (widen _ _)).symm),
   bgs.trans (congrArg (BitVec.setWidth 64) (Views.topBgs sig)).symm,
   f.trans (congrArg (BitVec.setWidth 64) (fcounter sig)).symm,
   ctrWord (by decide) (counter0 sig) (counters 0),
   ctrWord (by decide) (counter1 sig) (counters 1),
   ctrWord (by decide) (counter2 sig) (counters 2),
   ctrWord (by decide) (counter3 sig) (counters 3)⟩
end ShrincsGolfCandidate.V3.Compact2941.SignMachine
