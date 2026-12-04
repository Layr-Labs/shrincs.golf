import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignPacket
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireEntry
namespace ShrincsGolfCandidate.Sparse2928.SignFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon SignDecodeDivWord
set_option maxRecDepth 18000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 30000
local instance (a : Word) : Decidable (SignPrep.beyond a) := by unfold SignPrep.beyond SignClear.outside;infer_instance
local instance (a : Word) : Decidable (SignPacket.outside a) := by unfold SignPacket.outside;infer_instance
abbrev loaded (sk : SecretKey) (m : Message) := initialState Images.submission .sign (sk,m)
def withKey (sk : SecretKey) := SignDecodeData.embedded.writeBytesAsWords 0 (bytes sk)

theorem loaded_mem (sk : SecretKey) (m : Message) (a : Word) :
    (loaded sk m).getMem a=((withKey sk).writeBytesAsWords 48 (bytes m)).getMem a := rfl

theorem actual (sk : SecretKey) (m : Message) : SignPacket.Words (loaded sk m) sk m := by
  constructor
  · intro i;rw [loaded_mem]
    have x:(W (8*i.val)).toNat=8*i.val:=Nat.mod_eq_of_lt (by omega)
    apply (VerifyWireEntry.written_out m (withKey sk) 48 _ (by decide) (Or.inl (by omega))).trans
    rw [show 64*i.val=8*(8*i.val) by omega]
    simpa [withKey] using written_value 32 sk 0 (8*i.val) SignDecodeData.embedded (by decide) (by omega) (by omega)
  · intro i;rw [loaded_mem]
    unfold _root_.Sparse2928.mword;rw [show 64*i.val=8*(8*i.val) by omega]
    exact written_value 32 m 48 (8*i.val) (withKey sk) (by decide) (by omega) (by omega)
  · intro a ha;rw [loaded_mem]
    exact (VerifyWireEntry.written_out m (withKey sk) 48 a (by decide) (Or.inr (by omega))).trans
      (VerifyWireEntry.written_out sk SignDecodeData.embedded 0 a (by decide) (Or.inr (by omega)))

shrincs_block launch := pathRun {} Images.signImage 0x279c 20 0x1000 (pin SymState.init .x2 0xfffdf0)

theorem start (sk : SecretKey) (msg : Message) :
    let s:=loaded sk msg
    ∃ t,Steps Images.signImage s launch.res.steps launch.res.cycles t ∧ SignPrep.In t ∧ SignPacket.Words t sk msg ∧
      t.getReg .x1=0x2e84 ∧ t.getReg .x8=80 := by
  intro s
  let t:=launch.res.toState s
  have path:=path_steps (s:=s) launch trivial (pin_entry (init_entry s (initialState_pc _ _ _)) rfl)
  have m (a : Word) (ha:a.toNat<0xfffde0 ∨ 0xfffdf0≤a.toNat) : t.getMem a=s.getMem a :=
    result_frame_outside_constants launch.res s 0xfffde0 0xfffdf0 a ha (by decide +kernel)
  have w:=actual sk msg
  refine ⟨t,path,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨?_,?_,?_⟩,rfl,rfl⟩
  · intro i;exact (m _ (by fin_cases i <;> exact Or.inl (by decide))).trans (w.key i)
  · intro i;exact (m _ (by fin_cases i <;> exact Or.inl (by decide))).trans (w.msg i)
  · intro a ha;exact (m _ (Or.inr ha)).trans (w.data a ha)

theorem prepared (sk : SecretKey) (m : Message) :
    ∃ k c t,Steps Images.signImage (loaded sk m) k c t ∧ k≤18650 ∧ c≤18650 ∧ SignSalt.Pre t sk m ∧
      t.getReg .x18=0 ∧ t.getMem (SignPrep.address 0)=0x2e84 ∧ t.getMem (SignPrep.address 1)=80 ∧
      (∀ i : Fin 4,t.getMem (W (8*i.val))=sk.extractLsb' (64*i.val) 64) := by
  obtain ⟨s,p0,h,w,ret,savedOut⟩:=start sk m
  obtain ⟨k1,c1,v,p1,kb,cb,pc,held,fr⟩:=SignPrep.clear s h
  have vw:SignPacket.Words v sk m:=by
    constructor
    · intro i;exact (fr.mem _ (by fin_cases i <;> decide +kernel)).trans (w.key i)
    · intro i;exact (fr.mem _ (by fin_cases i <;> decide +kernel)).trans (w.msg i)
    · intro a ha;exact (fr.mem _ (by unfold SignPrep.beyond SignClear.outside;omega)).trans (w.data a ha)
  obtain ⟨k2,c2,t,p2,kb2,cb2,pre,seed,frame⟩:=SignPacket.bridge v sk m pc held vw
  have save (i:Fin 13):t.getMem (SignPrep.address i)=s.getReg (SignPrep.saved i) :=
    (frame _ (by fin_cases i <;> decide +kernel)).trans (fr.saves i)
  refine ⟨_,_,t,(p0.trans p1).trans p2,?_,?_,pre,seed,(save 0).trans ret,(save 1).trans savedOut,fun i=>(frame _ (by fin_cases i <;> decide +kernel)).trans (vw.key i)⟩
  · have hh:launch.res.steps≤30 :=by decide +kernel
    omega
  · have hh:launch.res.cycles≤30 :=by decide +kernel
    omega
end ShrincsGolfCandidate.Sparse2928.SignFront
#print axioms ShrincsGolfCandidate.Sparse2928.SignFront.prepared
