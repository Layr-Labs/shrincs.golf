import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeRouteBlocks
import ShrincsGolfCandidate.Sparse2928.Proof.SparseAccessors
import ShrincsGolfCandidate.Sparse2928.Proof.SparseTranscript

namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeRouteLow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv
open VerifyDecodeRouteBlocks DigestGate
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

abbrev getU32 (s : MachineState) (a : Word) : Nat := (s.getWord32 a).toNat
def owner (c : Coordinates) (j : Fin 11) := (SampleTape.owner c.2.1 c.2.2.1 j).addr
def edge (c : Coordinates) (j : Fin 11) := if h:j.val<10 then (c.2.2.1 ⟨j.val,h⟩).val else c.2.2.2.1.val
private def initW (a : Word) := (a <<< 22) >>> 58
private def packed (a b : Word) := (b <<< 22) ||| (a >>> 42)
private def stream (w : Word) : Nat → Word
  | 0 => w
  | j+1 => stream w j >>> 4
private def edgeW (w : Word) (j : Nat) : Word := (if j<10 then 15 else 7) &&& stream w j
private def ownW (a w : Word) : Nat → Word
  | 0 => initW a
  | j+1 => (edgeW w j + (ownW a w j <<< 4)) &&& 255

private theorem keep_and (z : Word) (a b : BitVec 32) :
    extractWord32 (replaceWord32 (replaceWord32 z 0 a) 1 b) 0=a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [extractWord32,replaceWord32,BitVec.truncate,BitVec.zeroExtend,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
private theorem get_high (z : Word) (a : BitVec 32) : extractWord32 (replaceWord32 z 1 a) 1=a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [extractWord32,replaceWord32,BitVec.truncate,BitVec.zeroExtend,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
private theorem get_low (z : Word) (a : BitVec 32) : extractWord32 (replaceWord32 z 0 a) 0=a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [extractWord32,replaceWord32,BitVec.truncate,BitVec.zeroExtend,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]

private theorem o0 (s : MachineState) : (route.res.toState s).getWord32 0xffeb14=(ownW (s.getMem 0xffea08) (packed (s.getMem 0xffea08) (s.getReg .x12)) 0).truncate 32 := get_high ..
private theorem o1 (s : MachineState) : (route.res.toState s).getWord32 0xffeb18=(ownW (s.getMem 0xffea08) (packed (s.getMem 0xffea08) (s.getReg .x12)) 1).truncate 32 := keep_and ..
private theorem o2 (s : MachineState) : (route.res.toState s).getWord32 0xffeb1c=(ownW (s.getMem 0xffea08) (packed (s.getMem 0xffea08) (s.getReg .x12)) 2).truncate 32 := get_high ..
private theorem o3 (s : MachineState) : (route.res.toState s).getWord32 0xffeb20=(ownW (s.getMem 0xffea08) (packed (s.getMem 0xffea08) (s.getReg .x12)) 3).truncate 32 := keep_and ..
private theorem o4 (s : MachineState) : (route.res.toState s).getWord32 0xffeb24=(ownW (s.getMem 0xffea08) (packed (s.getMem 0xffea08) (s.getReg .x12)) 4).truncate 32 := get_high ..
private theorem o5 (s : MachineState) : (route.res.toState s).getWord32 0xffeb28=(ownW (s.getMem 0xffea08) (packed (s.getMem 0xffea08) (s.getReg .x12)) 5).truncate 32 := keep_and ..
private theorem o6 (s : MachineState) : (route.res.toState s).getWord32 0xffeb2c=(ownW (s.getMem 0xffea08) (packed (s.getMem 0xffea08) (s.getReg .x12)) 6).truncate 32 := get_high ..
private theorem o7 (s : MachineState) : (route.res.toState s).getWord32 0xffeb30=(ownW (s.getMem 0xffea08) (packed (s.getMem 0xffea08) (s.getReg .x12)) 7).truncate 32 := keep_and ..
private theorem o8 (s : MachineState) : (route.res.toState s).getWord32 0xffeb34=(ownW (s.getMem 0xffea08) (packed (s.getMem 0xffea08) (s.getReg .x12)) 8).truncate 32 := get_high ..
private theorem o9 (s : MachineState) : (route.res.toState s).getWord32 0xffeb38=(ownW (s.getMem 0xffea08) (packed (s.getMem 0xffea08) (s.getReg .x12)) 9).truncate 32 := keep_and ..
private theorem o10 (s : MachineState) : (route.res.toState s).getWord32 0xffeb3c=(ownW (s.getMem 0xffea08) (packed (s.getMem 0xffea08) (s.getReg .x12)) 10).truncate 32 := get_high ..
private theorem e0 (s : MachineState) : (route.res.toState s).getWord32 0xffeb40=(edgeW (packed (s.getMem 0xffea08) (s.getReg .x12)) 0).truncate 32 := keep_and ..
private theorem e1 (s : MachineState) : (route.res.toState s).getWord32 0xffeb44=(edgeW (packed (s.getMem 0xffea08) (s.getReg .x12)) 1).truncate 32 := get_high ..
private theorem e2 (s : MachineState) : (route.res.toState s).getWord32 0xffeb48=(edgeW (packed (s.getMem 0xffea08) (s.getReg .x12)) 2).truncate 32 := keep_and ..
private theorem e3 (s : MachineState) : (route.res.toState s).getWord32 0xffeb4c=(edgeW (packed (s.getMem 0xffea08) (s.getReg .x12)) 3).truncate 32 := get_high ..
private theorem e4 (s : MachineState) : (route.res.toState s).getWord32 0xffeb50=(edgeW (packed (s.getMem 0xffea08) (s.getReg .x12)) 4).truncate 32 := keep_and ..
private theorem e5 (s : MachineState) : (route.res.toState s).getWord32 0xffeb54=(edgeW (packed (s.getMem 0xffea08) (s.getReg .x12)) 5).truncate 32 := get_high ..
private theorem e6 (s : MachineState) : (route.res.toState s).getWord32 0xffeb58=(edgeW (packed (s.getMem 0xffea08) (s.getReg .x12)) 6).truncate 32 := keep_and ..
private theorem e7 (s : MachineState) : (route.res.toState s).getWord32 0xffeb5c=(edgeW (packed (s.getMem 0xffea08) (s.getReg .x12)) 7).truncate 32 := get_high ..
private theorem e8 (s : MachineState) : (route.res.toState s).getWord32 0xffeb60=(edgeW (packed (s.getMem 0xffea08) (s.getReg .x12)) 8).truncate 32 := keep_and ..
private theorem e9 (s : MachineState) : (route.res.toState s).getWord32 0xffeb64=(edgeW (packed (s.getMem 0xffea08) (s.getReg .x12)) 9).truncate 32 := get_high ..
private theorem e10 (s : MachineState) : (route.res.toState s).getWord32 0xffeb68=(edgeW (packed (s.getMem 0xffea08) (s.getReg .x12)) 10).truncate 32 := get_low ..

private theorem physical (s : MachineState) :
    let t:=route.res.toState s
    let a:=s.getMem 0xffea08
    let b:=s.getReg .x12
    let w:=packed a b
    t.getMem 0xffeb08=(a<<<28)>>>28 ∧
    t.getWord32 0xffeb10=(initW a).truncate 32 ∧
    (∀ j : Fin 11,t.getWord32 (BitVec.ofNat 64 (0xffeb08+12+4*j.val))=(ownW a w j.val).truncate 32) ∧
    (∀ j : Fin 11,t.getWord32 (BitVec.ofNat 64 (0xffeb08+56+4*j.val))=(edgeW w j.val).truncate 32) := by
  refine ⟨rfl,keep_and ..,?_,?_⟩
  · intro j
    fin_cases j
    · exact o0 s
    · exact o1 s
    · exact o2 s
    · exact o3 s
    · exact o4 s
    · exact o5 s
    · exact o6 s
    · exact o7 s
    · exact o8 s
    · exact o9 s
    · exact o10 s
  · intro j
    fin_cases j
    · exact e0 s
    · exact e1 s
    · exact e2 s
    · exact e3 s
    · exact e4 s
    · exact e5 s
    · exact e6 s
    · exact e7 s
    · exact e8 s
    · exact e9 s
    · exact e10 s

private theorem field_cover (d : BitVec 256) :
    (((d.extractLsb' 0 64)<<<28)>>>28)=((d.extractLsb' 0 36).setWidth 64) ∧
    initW (d.extractLsb' 0 64)=(d.extractLsb' 36 6).setWidth 64 ∧
    packed (d.extractLsb' 0 64) (d.extractLsb' 64 64)=d.extractLsb' 42 64 := by
  refine ⟨?_,?_,?_⟩
  all_goals apply BitVec.eq_of_getLsbD_eq; intro i hi
  · by_cases h:i<36
    all_goals simp (disch:=omega) only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_of_ge,
      decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,
      Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · by_cases h:i<6
    all_goals simp (disch:=omega) only [initW,BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_of_ge,
      decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,
      Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)
  · by_cases h:i<22
    all_goals simp (disch:=omega) only [packed,BitVec.getLsbD_extractLsb',BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_of_ge,
      decide_eq_true,decide_eq_false,decide_true,decide_false,Bool.not_true,Bool.not_false,
      Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,Bool.or_false,Bool.false_or,if_pos,if_neg,Nat.zero_add]
    all_goals first | rfl | (congr 1 <;> omega)

private theorem stream_eq (w : Word) (j : Nat) : stream w j=w>>>(4*j) := by
  induction j with
  | zero => simp [stream]
  | succ j ih => rw [stream,ih,←BitVec.shiftRight_add];congr 1

private theorem field_nat {n : Nat} (v : BitVec n) (h : n≤64) : (v.setWidth 64).toNat=v.toNat := by
  rw [BitVec.toNat_setWidth];exact Nat.mod_eq_of_lt (lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) h))

private theorem edge_nat (d : BitVec 256) (c : Coordinates) (h : read d=some c) (j : Fin 11) :
    (edgeW (d.extractLsb' 42 64) j).toNat=edge c j := by
  have v:=j.isLt
  by_cases sm:j.val<10
  · rw [edge,dif_pos sm,middle_edge_field h,edgeW,if_pos sm,stream_eq]
    change (2^4-1) &&& ((d.extractLsb' 42 64) >>> (4*j.val)).toNat = _
    rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ushiftRight,BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,width_mod _ _ _ _ (by fin_cases j <;> decide),
      Nat.div_div_eq_div_mul]
    rw [show (2:Nat)^(4*j.val)=16^j.val by rw [Nat.pow_mul]]
  · have last : j.val=10:=by omega
    rw [edge,dif_neg sm,end_edge_field h,edgeW,if_neg sm,stream_eq,last]
    change (2^3-1) &&& ((d.extractLsb' 42 64) >>> 40).toNat = _
    rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ushiftRight,BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,width_mod _ _ _ _ (by decide),
      Nat.div_div_eq_div_mul]
    rfl

private theorem owner_step (e u : Word) (he : e.toNat<16) (_hu : u.toNat<256) :
    ((e+(u<<<4)) &&& 255).toNat=u.toNat%16*16+e.toNat := by
  change (e+(u<<<4)).toNat &&& (2^8-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

private theorem owner_nat (d : BitVec 256) (c : Coordinates) (h : read d=some c) (j : Fin 11) :
    (ownW (d.extractLsb' 0 64) (d.extractLsb' 42 64) j).toNat=owner c j := by
  induction j using Fin.induction with
  | zero =>
    change (initW _).toNat=c.2.1.1.val*16+c.2.1.2.val
    rw [(field_cover d).2.1,field_nat _ (by decide),BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,owner_field h]
  | succ j ih =>
    change ((edgeW _ j.val+(ownW _ _ j.val <<< 4)) &&& 255).toNat=(SampleTape.owner _ _ j.succ).addr
    have e:=edge_nat d c h j.castSucc
    rw [edge,dif_pos (show j.castSucc.val<10 from j.isLt)] at e
    change (edgeW _ j.val).toNat=(c.2.2.1 j).val at e
    have u:=Owner.addr_lt (SampleTape.owner c.2.1 c.2.2.1 j.castSucc)
    change (ownW _ _ j.val).toNat=(SampleTape.owner _ _ j.castSucc).addr at ih
    rw [owner_step _ _ (by rw [e];exact (c.2.2.1 j).isLt) (by rw [ih];exact u),
      e,ih,SampleTape.owner_shift,Owner.shift_addr]

private theorem trunc_nat (w : Word) (x : Nat) (h : w.toNat=x) (bound : x<2^32) :
    (w.truncate 32).toNat=x := by
  change w.toNat%2^32=_
  rw [h,Nat.mod_eq_of_lt bound]

theorem low (s : MachineState) (d : BitVec 256) (c : Coordinates) (accepted : read d=some c)
    (w0 : s.getMem 0xffea08=d.extractLsb' 0 64) (w1 : s.getReg .x12=d.extractLsb' 64 64) :
    let t:=route.res.toState s
    t.getMem 0xffeb08=BitVec.ofNat 64 c.1.val ∧
    getU32 t 0xffeb10=c.2.1.1.val*16+c.2.1.2.val ∧
    (∀ j : Fin 11,getU32 t (BitVec.ofNat 64 (0xffeb08+12+4*j.val))=owner c j) ∧
    (∀ j : Fin 11,getU32 t (BitVec.ofNat 64 (0xffeb08+56+4*j.val))=edge c j) := by
  obtain ⟨p,init,os,es⟩:=physical s
  dsimp only at p init os es ⊢
  rw [w0,(field_cover d).1] at p
  rw [w0] at init
  rw [w0,w1,(field_cover d).2.2] at os es
  refine ⟨?_,?_,?_,?_⟩
  · rw [p,position_field accepted]
    apply BitVec.eq_of_toNat_eq
    rw [field_nat _ (by decide),BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
    omega
  · unfold getU32;rw [init]
    apply trunc_nat
    · rw [(field_cover d).2.1,field_nat _ (by decide),BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,owner_field accepted]
    · have v:=c.2.1.1.isLt;have z:=c.2.1.2.isLt;omega
  · intro j;unfold getU32;rw [os j]
    exact trunc_nat _ _ (owner_nat d c accepted j) (lt_trans (Owner.addr_lt _) (by decide))
  · intro j;unfold getU32;rw [es j]
    apply trunc_nat _ _ (edge_nat d c accepted j)
    unfold edge;split
    · exact lt_trans (Fin.isLt _) (by decide)
    · exact lt_trans (Fin.isLt _) (by decide)

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeRouteLow
