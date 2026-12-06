import ShrincsGolfCandidate.Caps2833.WirePlaneInverse

set_option Elab.async false
namespace F5Caps2833.Wire
open Radix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 24000
set_option maxRecDepth 8192
attribute [local irreducible] pack digit Simplex.decode4

theorem decode_of_physicalChecks (r : Bool) (raw : Raw) (ok : physicalChecks r raw) :
    decode r raw=some (assemble r (readPlane raw)) := by
  let m := assemble r (readPlane raw)
  have valid : Valid r m := valid_assemble _ _ (smalls_read raw) ok.2.2
  have bv : raw.toNat<volume widths 10 := by rw [widths_volume];exact raw.isLt
  have exactPacked := pack_recover widths (plane r m) 10 raw.toNat bv
    (recovered _ _ (smalls_read raw) ok.1 ok.2.1)
  have encoded : encode r m=raw := by unfold encode;rw [exactPacked,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  simp only [decode,show assemble r (readPlane raw)=m from rfl,valid,encoded,and_self,if_true]

theorem physicalChecks_of_decode {r : Bool} {raw : Raw} {m : Material} (hd : decode r raw=some m) :
    physicalChecks r raw := by
  have v := valid_decode hd
  have E := encode_decode hd
  have hp (i : Nat) (hh : i<10) : readPlane raw i=plane r m i := by
    rw [←E];exact readPlane_encode v _ hh
  refine ⟨?_,?_,?_⟩
  · intro g hg
    rw [hp _ (by omega),plane_block _ _ _ hg]
    simpa only [block,volume_const] using pack_bound (n:=36) (fun _=>radix) (fun j=>hi m (36*g+j))
      (fun j hj=>hi_bound v _ (by omega))
  · rw [hp 9 (by decide)]
    exact pack_bound (n:=38) (tailRad r) (tailValue r m) (tail_bound v)
  · rw [assemble_fields v _ hp]
    exact v.2.1

theorem decode_iff_physicalChecks (r : Bool) (raw : Raw) :
    (decode r raw).isSome=true ↔ physicalChecks r raw := by
  constructor
  · cases e : decode r raw with
    | none => simp
    | some m => intro _;exact physicalChecks_of_decode e
  · intro ok;rw [decode_of_physicalChecks r raw ok];rfl

#print axioms decode_iff_physicalChecks
end F5Caps2833.Wire
