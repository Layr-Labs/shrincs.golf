import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.Rod
local notation "ED"=>BitVec.ofNat 64
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
abbrev KG_SP69 : Nat:=0xfffd00
theorem qjt : ∀ i < 16,kroWords.getD i 0=roWords.getD (48+i) 0:=by decide +kernel
theorem qju : ∀ i < 80,kroWords.getD (16+i) 0=msWords.getD (240+i) 0:=by decide +kernel
theorem kro_len : kroBytes.length=768:=by decide +kernel
theorem kro_words : ∀ i < 96,bytesToWordLE ((kroBytes.drop (8*i)).take 8)=kroWords.getD i 0:=by decide +kernel
theorem keygen_fold (sk : SecretKey) : initialState submission69 .keygen sk =
  ((RodInit.dataSt KG_SP69 kroBytes).writeBytesAsWords (ED 0) (bytes sk)).setReg .x2 (ED KG_SP69):=by
 have h : initialState submission69 .keygen sk=((initialMachine.writeBytesAsWords (ED (dataBase keygenImage)) kroBytes).writeBytesAsWords
  (ED 0) (bytes sk)).setReg .x2 (ED (dataBase keygenImage)):=rfl
 rw [h,dataBase_keygen]
theorem keygen_init (sk : SecretKey) : let s:=initialState submission69 .keygen sk
    s.pc=0x1000#64∧s.getReg .x2=ED KG_SP69∧SkSeedInMem s (skSeedOf sk)∧MetaAt s (ED KG_SP69) 3 ∧
      MsTabAt s (ED (KG_SP69+128)) 3:=by
  rw [keygen_fold]
  set d:=RodInit.dataSt KG_SP69 kroBytes with hd
  have m : ∀ a,((d.writeBytesAsWords (ED 0) (bytes sk)).setReg .x2 (ED KG_SP69)).getMem a =
    (d.writeBytesAsWords (ED 0) (bytes sk)).getMem a:=fun _ => rfl
  have hne : ∀ a : Word,32≤a.toNat→(d.writeBytesAsWords (ED 0) (bytes sk)).getMem a=d.getMem a:=fun a h =>
    RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  have hro : ∀ i < 96,d.getMem (ED (KG_SP69+8*i))=kroWords.getD i 0:=fun i hi =>
    (RodInit.load_word kroBytes i KG_SP69 initialMachine (by rw [kro_len];decide) (by rw [kro_len];omega)).trans (kro_words i hi)
  refine ⟨by simp only [hd,MachineState.pc_setReg,MachineState.pc_writeBytesAsWords];rfl,MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
      (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩,fun i hi => ?_,fun i hi => ?_⟩
  · rw [bv_ofNat_add,m,hne _ (by rw [bv_ofNat_toNat_of_lt (by unfold KG_SP69;omega)];unfold KG_SP69;omega),hro i (by omega)]
    exact qjt i hi
  · change i < 80 at hi
    rw [bv_ofNat_add,show KG_SP69+128+8*i=KG_SP69+8*(16+i) by unfold KG_SP69;omega,
      m,hne _ (by rw [bv_ofNat_toNat_of_lt (by unfold KG_SP69;omega)];unfold KG_SP69;omega),hro (16+i) (by omega)]
    exact qju i hi
end ShrincsGolfCandidate.S2769.Machine
