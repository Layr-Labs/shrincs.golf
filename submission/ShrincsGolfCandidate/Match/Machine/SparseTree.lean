import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.DpLink
import ShrincsGolfCandidate.Match.Machine.BootPack
import ShrincsGolfCandidate.Match.Machine.MulAddCode
import ShrincsGolfCandidate.Match.Machine.SignerDecoder
import ShrincsGolfCandidate.Match.Machine.NttLoaded
import ShrincsGolfCandidate.Match.Machine.NttRun
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.Ntt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open TreeField
open Pass (w)
open CosetNTT.Clip (D)
open CosetNTT (size)
open S2795.Red.Gen (digits)
theorem startNodeAt {l : Fin 4} {s : MachineState} {addr : Word}
    (X : Nat) (x : CosetNTT.Pos l)
    (h : cellLimbs s addr =
      packedWords (CosetNTT.Clip.start (digits CosetNTT.P (D l) X) x).val) :
    NodeAt s addr (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2) := by
  let v := CosetNTT.Clip.start (digits CosetNTT.P (D l) X) x
  rw [CosetNTT.Clip.startOf_eq, FieldRun.nodeAt_field v.isLt]
  simp only [cellLimbs,cell,packedWords,Prod.mk.injEq] at h
  refine ⟨BitVec.eq_of_toNat_eq ?_,BitVec.eq_of_toNat_eq ?_,BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_ofNat]; exact h.1
  · rw [BitVec.toNat_ofNat]; exact h.2.1
  · rw [BitVec.toNat_ofNat, ← h.2.2, Nat.mod_eq_of_lt (BitVec.isLt _)]
theorem transform_start_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    {l : Fin 4} (X : Nat) (j : Fin (CosetNTT.cosets l))
    {s : MachineState} {ro : Nat} (pc : s.pc = entry)
    (base : s.getReg .x8 = w ro) (load : Prep.Loaded ro s)
    (len : s.getReg .x10 = w (size l)) (count : s.getReg .x11 = w (D l))
    (coset : s.getReg .x12 = w j) (table : s.getReg .x13 = w (ro+twiddleOffset))
    (src : ∀ i, Prep.Input (l := l) (digits CosetNTT.P (D l) X) j i s) :
    ∃ t, Steps image s (transformSteps l j) (transformCycles l j) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ RegsPreserved transformRegs s t ∧
      MemEqOutside (Prep.frame l) s t ∧
      (∀ i, Prep.Input (l := l) (digits CosetNTT.P (D l) X) (j.val+1) i t) ∧
      ∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = j →
        NodeAt t (w (Pass.ptr (CosetNTT.place x).2))
          (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2) := by
  obtain ⟨t,run,ret,regs,mem,next,cells⟩ :=
    transform_run hc (digits CosetNTT.P (D l) X) j pc base load len count coset table src
  exact ⟨t,run,ret,regs,mem,next,fun x hx => startNodeAt X x (cells x hx)⟩
end ShrincsGolfCandidate.S2769.Machine.Ntt
namespace ShrincsGolfCandidate.S2769.Machine.TreeT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2769.Scheme
open CosetNTT (Pos place ix chains size leaves cosets)
open Survive.Fold91
def StartsAt (l : Fin 4) (X count : Nat) (s : MachineState) : Prop :=
  ∀ x : Pos l, (place x).1.val < count →
    NodeAt s (BitVec.ofNat 64 (0x50000+24*ix x))
      (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2)
variable {l : Fin 4} {X : Nat} {s t : MachineState}
theorem StartsAt.empty : StartsAt l X 0 s := fun _ h => absurd h (Nat.not_lt_zero _)
theorem StartsAt.append (j : Fin (cosets l)) (prev : StartsAt l X j s)
    (keep : ∀ a, 0x50000 ≤ a → a < 0x50000+24*(size l*j.val) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a))
    (current : ∀ x : Pos l, (place x).1 = j →
      NodeAt s (Ntt.Pass.w (Ntt.Pass.ptr (place x).2))
        (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2))
    (copy : ∀ i < size l, Ntt.cell t (BitVec.ofNat 64 (0x50000+24*(size l*j.val+i))) =
      Ntt.cell s (Ntt.Pass.w (Ntt.Pass.ptr i))) :
    StartsAt l X (j.val+1) t := by
  intro x hx
  have pos : 0 < size l := by fin_cases l <;> decide
  by_cases eq : (place x).1.val = j.val
  · have index : size l*j.val+(place x).2.val = ix x := by
      rw [← eq, Nat.add_comm]
      exact Nat.mod_add_div _ _
    have copied := copy _ (place x).2.isLt
    rw [index] at copied
    simp only [Ntt.cell,Prod.mk.injEq] at copied
    rw [NodeAt,copied.1,copied.2.1,copied.2.2]
    exact current x (Fin.ext eq)
  · have before : (place x).1.val < j.val := by omega
    have low : ix x < size l*j.val := by
      rw [Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul pos).mp before
    have old := prev x before
    rw [NodeAt,← BitVec.ofNat_add,← BitVec.ofNat_add] at old ⊢
    rw [keep _ (by omega) (by omega),keep _ (by omega) (by omega),keep _ (by omega) (by omega)]
    exact old
def leafSrc (l : Fin 4) (lf : Nat) := 0x50000+24*(lf*chains l)
def leafDst (lf : Nat) := 0xd4000+72*lf
theorem leafSpace (lf : Fin (leaves l)) : Space (leafSrc l lf) (leafDst lf) := by
  have hi := lf.isLt
  unfold leafSrc leafDst
  fin_cases l <;> norm_num [leaves,chains,htL,htN] at hi ⊢ <;> constructor <;> omega
theorem StartsAt.row (full : StartsAt l X (cosets l) s) (lf : Fin (leaves l)) :
    ∀ i < (row91 l).size, NodeAt s (BitVec.ofNat 64 (leafSrc l lf+24*i))
      (startOf l (coefsOf (CosetNTT.Clip.D l) X) lf i) := by
  intro i hi
  have n : (row91 l).size = chains l := by fin_cases l <;> rfl
  let x : Pos l := (lf,⟨i,n ▸ hi⟩)
  have addr : 0x50000+24*ix x = leafSrc l lf+24*i := by
    simp only [ix,x,leafSrc,Nat.mul_add,Nat.add_assoc]
  have atCell := full x (place x).1.isLt
  rwa [addr] at atCell
end ShrincsGolfCandidate.S2769.Machine.TreeT
namespace ShrincsGolfCandidate.S2769.Machine.TreeT.Scatter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Ntt (cell cell_preserved)
open Ntt.Pass (w ptr)
set_option maxRecDepth 8000
def code : List (BitVec 32) :=
  [0x00033e83#32,0x00833f03#32,0x01033f83#32,0x01de3023#32,0x01ee3423#32,
   0x01fe3823#32,0x01830313#32,0x018e0e13#32,0xfe5310e3#32]
abbrev regs : List Reg := [.x6,.x28,.x29,.x30,.x31]
shrincs_block copyBlock := symRun {} code 0x1000#64 9
variable {image : Image} {entry : Word} {s : MachineState}
private theorem readWord (st : SymState) (pc : Word) (off : Word) {v : E}
    (h : readMem {} ⟨some (.reg .x28), off⟩ st.mem = some (v, [])) :
    (st.toState s pc).getMem (s.getReg .x28 + off) = v.eval s := by
  rw [SymState.toState_getMem]
  exact readMem_sound h s ((Oblig.all_iff s []).mp trivial)
theorem turn (hc : CodeAt image entry code) (pc : s.pc = entry)
    {src dst stop : Nat} (a : s.getReg .x6 = w src) (b : s.getReg .x28 = w dst)
    (e : s.getReg .x5 = w stop) (sa : src%8 = 0) (da : dst%8 = 0)
    (sb : src+24 ≤ stop) (eb : stop ≤ dst) (db : dst+24 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = (if src+24 = stop then entry+36 else entry) ∧
      RegsPreserved regs s t ∧ MemEqOutside [(dst,dst+24)] s t ∧
      t.getReg .x6 = w (src+24) ∧ t.getReg .x28 = w (dst+24) ∧
      cell t (w dst) = cell s (w src) := by
  unfold MEMORY_BYTES at db
  have access {p i : Nat} (al : p%8 = 0) (ia : i%8 = 0) (bd : p+i+8 ≤ MEMORY_BYTES) :
      accessValid (w p + w i) 8 = true := by
    unfold MEMORY_BYTES at bd
    rw [w,w,bv_ofNat_add]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> first | exact bd | omega
  have run := symRun_reloc copyBlock rfl hc s pc (by
    simp only [Result.obligs,copyBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a,b]
    repeat' first | apply And.intro | apply access <;> first | assumption | decide | unfold MEMORY_BYTES; omega)
  let p := copyBlock.res.pc.eval s + (entry - 0x1000#64)
  let t := copyBlock.res.st.toState s p
  refine ⟨t,run,?_,SymState.regsPreserved rfl s p,?_,?_,?_,?_⟩
  · have eq : w src + 24#64 = w stop ↔ src+24 = stop := by
      change w src + w 24 = w stop ↔ _
      rw [w,w,w,bv_ofNat_add,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega)]
    rw [SymState.toState_pc]
    simp only [p,copyBlock.res,E.eval,BinOp.eval,CmpOp.eval,a,e,bne_iff_ne,ne_eq,eq,ite_not]
    split_ifs
    · simpa only [BitVec.add_zero] using bv_reloc_off entry 0#64 4132#64 36 rfl
    · simpa only [BitVec.add_zero] using bv_reloc_off entry 0#64 4096#64 0#64 rfl
  · apply SymState.memEqOutside s p
    intro kv hk q hq
    have h := hq _ (List.mem_cons_self ..)
    simp only [copyBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl <;>
      simp only [Addr.eval,E.eval,b,w,bv_ofNat_add] <;> rintro rfl <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at h <;> simp only at h <;> omega
  · change s.getReg .x6 + w 24 = _
    rw [a,w,w,bv_ofNat_add]
  · change s.getReg .x28 + w 24 = _
    rw [b,w,w,bv_ofNat_add]
  · have r0 := readWord (s := s) copyBlock.res.st p 0#64 (v := .ld (.reg .x6)) rfl
    have r8 := readWord (s := s) copyBlock.res.st p 8#64 (v := .ld (.bin .add (.reg .x6) (.c 8))) rfl
    have r16 := readWord (s := s) copyBlock.res.st p 16#64 (v := .ld (.bin .add (.reg .x6) (.c 16))) rfl
    rw [← a,← b]
    simp only [t,cell,E.eval,BinOp.eval,BitVec.add_zero] at r0 r8 r16 ⊢
    rw [r0,r8,r16]; rfl
theorem loop (hc : CodeAt image entry code) (n : Nat) (pc : s.pc = entry)
    {src dst : Nat} (a : s.getReg .x6 = w src) (b : s.getReg .x28 = w dst)
    (e : s.getReg .x5 = w (src+24*(n+1))) (sa : src%8 = 0) (da : dst%8 = 0)
    (sep : src+24*(n+1) ≤ dst) (db : dst+24*(n+1) ≤ MEMORY_BYTES) :
    ∃ t, Steps image s (9*(n+1)) (9*(n+1)) t ∧ t.pc = entry+36 ∧
      RegsPreserved regs s t ∧ MemEqOutside [(dst,dst+24*(n+1))] s t ∧
      ∀ i < n+1, cell t (w (dst+24*i)) = cell s (w (src+24*i)) := by
  induction n generalizing s src dst with
  | zero =>
    obtain ⟨t,run,tp,r,m,_,_,out⟩ := turn hc pc a b e sa da (by omega) sep db
    refine ⟨t,run,by simpa using tp,r,m,?_⟩
    intro i hi
    rw [show i = 0 by omega]; exact out
  | succ n ih =>
    obtain ⟨u,su,up,ur,um,ua,ub,out⟩ := turn hc pc a b e sa da (by omega) sep (by omega)
    rw [if_neg (by omega)] at up
    have ue : u.getReg .x5 = w (src+24+24*(n+1)) := by
      rw [ur _ (by decide),e,show src+24+24*(n+1) = src+24*(n+1+1) by omega]
    obtain ⟨t,ut,tp,tr,tm,copy⟩ := ih up ua ub ue (by omega) (by omega) (by omega) (by omega)
    refine ⟨t,(su.trans ut).of_eq (by omega) (by omega),tp,
      ur.trans tr (fun _ h => h) (fun _ h => h),?_,?_⟩
    · intro p h
      simp only [List.forall_mem_singleton] at h
      rw [tm p,um p] <;> simp only [List.forall_mem_singleton] <;> omega
    · rintro (_|i) hi
      · exact (cell_preserved (a := dst) (by omega) tm (by simp)).trans out
      · rw [show dst+24*(i+1) = dst+24+24*i by omega,
            show src+24*(i+1) = src+24+24*i by omega,copy i (by omega)]
        apply cell_preserved (by omega) um
        simp only [List.forall_mem_singleton]; omega
end ShrincsGolfCandidate.S2769.Machine.TreeT.Scatter
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Keygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
structure Table (ro : Nat) : Prop where
  aligned : ro % 8 = 0
  above : 0x100000 ≤ ro
  bound : ro+74616 ≤ MEMORY_BYTES
theorem Table.keep {ro : Nat} {s t : MachineState} (h : Table ro) (d : DataAt Ntt.data ro s)
    (f : ∀ a : Word, ro ≤ a.toNat → t.getMem a = s.getMem a) :
    DataAt Ntt.data ro t := by
  intro i hi
  refine (f _ ?_).trans (d i hi)
  rw [Ntt.data_length] at hi
  have b := h.bound
  unfold MEMORY_BYTES at b
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega
end ShrincsGolfCandidate.S2769.Machine.Survive.Keygen
namespace ShrincsGolfCandidate.S2769.Machine.TreeField
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769 (coefsOf htCoefs)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769 (coefsOf)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
private theorem driverWordLt {s : MachineState} {i : Nat} {ws : List Nat}
    (h : ConversionWords s i ws) : ∀ w ∈ ws, w < 2 ^ 32 := by
  intro w hm
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hm
  rw [← eq, ← List.getD_eq_getElem _ _ hj, ← h j hj]
  exact (s.getWord32 _).isLt
private theorem driver_run {image : Image} (s : MachineState) (l : Fin 4)
    (stop : s.getReg .x21 = BitVec.ofNat 64 (rawBase + 32 * prfCalls l))
    (count : s.getReg .x23 = BitVec.ofNat 64 (coefficients l))
    (hm : CodeAt image 0x1470 shortInit) (digits : CodeAt image 0x1484 conversionDigitCode)
    (hp : s.pc = 0x1470)
    (ws : List Nat) (hlen : ws.length = 8 * prfCalls l) (hw : ConversionWords s 0 ws) :
    let visits := conversionVisits (coefficients l) ws.length
    ∃ t, Steps image s (6 + 14 * coefficients l + 37 * visits)
        (6 + 14 * coefficients l + 46 * visits) t ∧
      t.pc = 0x1550 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (ShrincsGolfCandidate.S2769.coefsOf (coefficients l) (wordValue ws)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t := by
  intro visits
  let u := fixedInit.res.toState s
  have su : Steps image s 6 6 u := symRun_sound fixedInit hm s hp trivial
  have up : u.pc = 0x1484 := rfl
  have ur : ConversionRegs u (8 * prfCalls l) 0 (coefficients l) :=
    ⟨rfl,by fin_cases l <;> exact stop,rfl,count,rfl,rfl⟩
  have urg : RegsPreserved [.x20,.x22,.x24,.x25] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have hpos : 0 < coefficients l := by fin_cases l <;> decide
  obtain ⟨n, hn⟩ : ∃ n, coefficients l = n + 1 := ⟨coefficients l - 1, by omega⟩
  have hraw : ws.length ≤ (coefBase - rawBase) / 4 := by rw [hlen]; fin_cases l <;> decide
  have hwidth : 4 * (n + 1) ≤ ws.length := by rw [← hn, hlen]; fin_cases l <;> decide
  have hcoef : coefBase + 24 * (0 + (n + 1)) ≤ workBase := by rw [← hn]; fin_cases l <;> decide
  have uw : ConversionWords u 0 ws := by
    intro j hj
    simpa only [conversionWord, MachineState.getWord32, um] using hw j hj
  rw [← hlen, hn] at ur
  obtain ⟨t, ut, tp, tr, tc, tf⟩ := conversion_digits digits u up ws 0 n hraw hwidth hcoef ur uw
  rw [conversionCoefficients_eq _ _ (driverWordLt uw) hwidth, ← hn] at tc
  refine ⟨t, (su.trans ut).of_eq ?_ ?_, tp,
    urg.trans tr (by intro r; cases r <;> decide) (by intro r; cases r <;> decide), tc, ?_⟩
  · rw [← hn]; unfold visits; omega
  · rw [← hn]; unfold visits; omega
  · intro a ha
    rw [tf, um]
    simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, ← hn] using ha
theorem PrfAnswers.convert_driver {image : Image} {s : MachineState}
    {as : List (BitVec 256)} (l : Fin 4) (stop : s.getReg .x21 = BitVec.ofNat 64 (rawBase + 32 * prfCalls l))
    (count : s.getReg .x23 = BitVec.ofNat 64 (coefficients l))
    (hm : CodeAt image 0x1470 shortInit) (digits : CodeAt image 0x1484 conversionDigitCode)
    (hpc : s.pc = 0x1470) (ha : PrfAnswers s 0 as) (hlen : as.length = prfCalls l) :
    ∃ t, Steps image s (conversionSteps l - 4) (conversionCycles l - 4) t ∧
      t.pc = 0x1550 ∧ RegsPreserved conversionClob s t ∧
      CoefficientsAt t 0 (coefsOf (PairedVerify.NewRow.count l) (ShrincsGolfCandidate.S2795.joinAns as)) ∧
      MemEqOutside [(rawBase, coefBase), (coefBase, coefBase + 24 * coefficients l)] s t := by
  let ws := List.ofFn fun i : Fin (8 * as.length) => conversionWord s i
  have hw : ConversionWords s 0 ws := by
    intro i hi
    have him : i < 8 * as.length := by simpa [ws] using hi
    simp only [Nat.zero_add, ws, List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  have hwlen : ws.length = 8 * prfCalls l := by simp [ws, hlen]
  obtain ⟨t, st, tp, tr, tc, tf⟩ := driver_run s l stop count hm digits hpc ws hwlen hw
  have hnum : wordValue ws = ShrincsGolfCandidate.S2795.joinAns as :=
    ha.conversion_input (hlen ▸ (by fin_cases l <;> decide : prfCalls l ≤ 315))
  have hcoef : coefficients l = PairedVerify.NewRow.count l := by fin_cases l <;> decide
  rw [hnum, hcoef] at tc
  exact ⟨t, st.of_eq (by simp only [conversionSteps, hwlen]; omega) (by simp only [conversionCycles, hwlen]; omega),
    tp, tr, tc, tf⟩
end ShrincsGolfCandidate.S2769.Machine.TreeField
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Starts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Red.Gen (digits)
open ShrincsGolfCandidate.S2769.Scheme
open Ntt.Pass (w ptr)
open CosetNTT (size cosets)
open CosetNTT.Clip (D)
open TreeT (StartsAt)
open Link
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
abbrev pc (l : Fin 4) (off : Nat := 0) : Word :=
  if off = 0 then w (0x1444 + 16*l.val) else if l.val = 3 then 0x37f0 else 0x37ec
abbrev dst (l : Fin 4) (j : Nat) := 0x50000+24*(size l*j)
abbrev resume (l : Fin 4) (j : Nat) : Word := if j = cosets l then 0x37e0 else 0x3768
def descriptor (l : Fin 4) := w (D l * 524288 + cosets l * 16384 + size l * 8)
def params (l : Fin 4) := (DpBoot.layerParams.drop (4*l.val)).take 4
shrincs_block par0 := symRun {} (params 0) 0x1444#64 4
shrincs_block par1 := symRun {} (params 1) 0x1454#64 4
shrincs_block par2 := symRun {} (params 2) 0x1464#64 4
shrincs_block par3 := symRun {} (params 3) 0x1474#64 4
def launch : List (BitVec 32) :=
  [0x00140413#32, 0x00599a93#32, 0xc95fd0ef#32]
shrincs_block launchBlock := symRun {} launch 0x36c8#64 3
def convert : List (BitVec 32) :=
  [0x00040bb7#32, 0x017a8ab3#32, 0x01315b93#32, 0xd29fd0ef#32]
shrincs_block convertBlock := symRun {} convert 0x36d4#64 4
def resetCode : List (BitVec 32) :=
  [0x00018413#32, 0x00000393#32]
shrincs_block resetCodeBlock := symRun {} resetCode 0x36e4#64 2
def nttArgs : List (BitVec 32) :=
  [0x00315513#32, 0x60057513#32, 0x01315593#32, 0x00038613#32, 0x000066b7#32, 0xe5868693#32, 0x00d406b3#32, 0x881fd0ef#32]
shrincs_block nttArgsBlock := symRun {} nttArgs 0x36ec#64 8
def scatArgs : List (BitVec 32) :=
  [0x00c15e13#32, 0x003e7e13#32, 0x000032b7#32, 0x025e0e33#32]
shrincs_block scatArgsBlock := symRun {} scatArgs 0x370c#64 4
def scatHead : List (BitVec 32) :=
  [0x00048337#32, 0x01c302b3#32, 0x03c38e33#32, 0x00050eb7#32, 0x01de0e33#32]
shrincs_block scatHeadBlock := symRun {} scatHead 0x371c#64 5
def loopBack : List (BitVec 32) :=
  [0x00138393#32, 0x00e15293#32, 0x01f2f293#32, 0xf85396e3#32]
shrincs_block loopBackBlock := symRun {} loopBack 0x3754#64 4
def restore : List (BitVec 32) :=
  [0x00fa0137#32, 0xfee28293#32, 0x00028463#32]
shrincs_block restoreBlock := symRun {} restore 0x3764#64 3
abbrev finishTop := 0x8d1ff06f#32
def block := launch ++ convert ++ resetCode ++ nttArgs ++ scatArgs ++ scatHead ++
  TreeT.Scatter.code ++ loopBack ++ restore
def payload : List (BitVec 32) :=
  [0x01000eb7#32, 0xa70e8e93#32, 0x0001a337#32, 0x03833e03#32, 0x00001337#32, 0x0e033603#32, 0x00965593#32, 0x0e833503#32,
  0x00c51513#32, 0x00450513#32, 0x00114f37#32, 0xd1ff0f13#32, 0x879ff0ef#32, 0xfb1fe06f#32, 0x00c787b3#32, 0x00a686b3#32,
  0x00a6b333#32, 0x00b70733#32, 0x00b733b3#32, 0x00670733#32, 0x00673333#32, 0x007787b3#32, 0x006787b3#32, 0x000f0067#32,
  0x1ffa7293#32, 0x00629293#32, 0x005402b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32,
  0x0302b883#32, 0x000e0513#32, 0x000e8593#32, 0xbddfe06f#32]
structure Placed (im : Image) (_l : Fin 4) : Prop where
  core : CodeAt im 0x1004 Ntt.code
  prf : CodeAt im coefPrfEntry TreeField.prfCode
  ret : CodeAt im (coefPrfEntry+92) [0x00008067#32]
  fixed : CodeAt im 0x1470 TreeField.shortInit
  sharedDigit : CodeAt im 0x1484 TreeField.conversionDigitCode
  back : CodeAt im 0x1550 [0x00008067#32]
  start : CodeAt im 0x36c8 launch
  call : CodeAt im 0x36d4 convert
  reset : CodeAt im 0x36e4 resetCode
  arg : CodeAt im 0x36ec nttArgs
  scatCall : CodeAt im 0x370c scatArgs
  scatH : CodeAt im 0x371c scatHead
  move : CodeAt im 0x3730 TreeT.Scatter.code
  next : CodeAt im 0x3754 loopBack
  done : CodeAt im 0x3764 restore
variable {im : Image} {l : Fin 4} {s t : MachineState} {j X ro : Nat}
theorem launch_run (hc : Placed im l) (conf : CodeAt im (pc l) (params l)) (hp : s.pc = pc l) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = coefPrfEntry ∧ t.getReg .x1 = 0x36d4 ∧
      t.getReg .x8 = TreeField.prfHeader l 0 ∧ t.getReg .x19 = w (TreeField.prfCalls l) ∧
      t.getReg .x21 = w (32 * TreeField.prfCalls l) ∧ t.getReg .x2 = descriptor l ∧
      RegsPreserved [.x1,.x2,.x8,.x19,.x21] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  fin_cases l
  · let u := par0.res.toState s
    have a : Steps im s 4 4 u := symRun_sound par0 conf s hp trivial
    have b := symRun_sound launchBlock hc.start u rfl trivial
    refine ⟨_,a.trans b,rfl,rfl,rfl,rfl,rfl,rfl,?_,fun _ => rfl⟩
    exact (SymState.regsPreserved (clob := [.x2,.x8,.x19]) rfl s _).trans
      (SymState.regsPreserved (clob := [.x1,.x8,.x21]) rfl u _) (by decide) (by decide)
  · let u := par1.res.toState s
    have a : Steps im s 4 4 u := symRun_sound par1 conf s hp trivial
    have b := symRun_sound launchBlock hc.start u rfl trivial
    refine ⟨_,a.trans b,rfl,rfl,rfl,rfl,rfl,rfl,?_,fun _ => rfl⟩
    exact (SymState.regsPreserved (clob := [.x2,.x8,.x19]) rfl s _).trans
      (SymState.regsPreserved (clob := [.x1,.x8,.x21]) rfl u _) (by decide) (by decide)
  · let u := par2.res.toState s
    have a : Steps im s 4 4 u := symRun_sound par2 conf s hp trivial
    have b := symRun_sound launchBlock hc.start u rfl trivial
    refine ⟨_,a.trans b,rfl,rfl,rfl,rfl,rfl,rfl,?_,fun _ => rfl⟩
    exact (SymState.regsPreserved (clob := [.x2,.x8,.x19]) rfl s _).trans
      (SymState.regsPreserved (clob := [.x1,.x8,.x21]) rfl u _) (by decide) (by decide)
  · let u := par3.res.toState s
    have a : Steps im s 4 4 u := symRun_sound par3 conf s hp trivial
    have b := symRun_sound launchBlock hc.start u rfl trivial
    refine ⟨_,a.trans b,rfl,rfl,rfl,rfl,rfl,rfl,?_,fun _ => rfl⟩
    exact (SymState.regsPreserved (clob := [.x2,.x8,.x19]) rfl s _).trans
      (SymState.regsPreserved (clob := [.x1,.x8,.x21]) rfl u _) (by decide) (by decide)
theorem convert_call (hc : Placed im l) (hp : s.pc = 0x36d4)
    (raw : s.getReg .x21 = w (32 * TreeField.prfCalls l)) (tag : s.getReg .x2 = descriptor l) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = 0x1470 ∧ t.getReg .x1 = 0x36e4 ∧
      t.getReg .x21 = w (TreeField.rawBase + 32 * TreeField.prfCalls l) ∧
      t.getReg .x23 = w (TreeField.coefficients l) ∧
      RegsPreserved [.x1,.x21,.x23] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_sound convertBlock hc.call s hp trivial,rfl,rfl,?_,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  all_goals simp only [Result.toState_getReg,convertBlock.res,RegFile.get,E.eval,BinOp.eval,raw,tag]
  all_goals fin_cases l <;> rfl
theorem ntt_call (hc : Placed im l) (hp : s.pc = 0x36ec)
    (tag : s.getReg .x2 = descriptor l) (base : s.getReg .x8 = w ro) (idx : s.getReg .x7 = w j) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = 0x1004 ∧ t.getReg .x1 = 0x370c ∧
      t.getReg .x10 = w (size l) ∧ t.getReg .x11 = w (D l) ∧ t.getReg .x12 = w j ∧
      t.getReg .x13 = w (ro+Ntt.twiddleOffset) ∧
      RegsPreserved [.x1,.x10,.x11,.x12,.x13] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_,symRun_sound nttArgsBlock hc.arg s hp trivial,rfl,rfl,?_,?_,idx,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · simp only [Result.toState_getReg,nttArgsBlock.res,RegFile.get,E.eval,BinOp.eval,tag]
    fin_cases l <;> rfl
  · simp only [Result.toState_getReg,nttArgsBlock.res,RegFile.get,E.eval,BinOp.eval,tag]
    fin_cases l <;> rfl
  · change s.getReg .x8 + w Ntt.twiddleOffset = _
    rw [base,w,w,bv_ofNat_add]
theorem copy_base (hc : Placed im l) (hp : s.pc = 0x370c) (idx : s.getReg .x7 = w j)
    (tag : s.getReg .x2 = descriptor l) :
    ∃ t, Steps im s 9 15 t ∧ t.pc = 0x3730 ∧ t.getReg .x6 = w 0x48000 ∧
      t.getReg .x5 = w (ptr (size l)) ∧ t.getReg .x28 = w (dst l j) ∧
      RegsPreserved [.x5,.x6,.x28,.x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  let u := scatArgsBlock.res.toState s
  have su : Steps im s 4 7 u := symRun_sound scatArgsBlock hc.scatCall s hp trivial
  have up : u.pc = 0x371c := rfl
  have ur : RegsPreserved [.x5,.x28] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have u28 : u.getReg .x28 = w (24 * size l) := by
    simp only [u,Result.toState_getReg,scatArgsBlock.res,RegFile.get,E.eval,BinOp.eval,tag]
    fin_cases l <;> rfl
  have sh := symRun_sound scatHeadBlock hc.scatH u up trivial
  let t := scatHeadBlock.res.toState u
  have gr : RegsPreserved [.x5,.x6,.x28,.x29] u t := SymState.regsPreserved rfl u _
  have gm : ∀ a, t.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have x5eq : t.getReg .x5 = w (ptr (size l)) := by
    simp only [t,Result.toState_getReg,scatHeadBlock.res,RegFile.get,E.eval,BinOp.eval,u28]
    fin_cases l <;> rfl
  have x28eq : t.getReg .x28 = w (dst l j) := by
    simp only [t,Result.toState_getReg,scatHeadBlock.res,RegFile.get,E.eval,BinOp.eval,
      ur .x7 (by decide),idx,u28]
    change BitVec.ofNat 64 j * BitVec.ofNat 64 (24*size l) + BitVec.ofNat 64 0x50000 = BitVec.ofNat 64 (dst l j)
    rw [← BitVec.ofNat_mul,← BitVec.ofNat_add]
    congr 1; unfold dst
    rw [Nat.add_comm,Nat.mul_comm j,Nat.mul_assoc]
  refine ⟨t,su.trans sh,rfl,rfl,x5eq,x28eq,
    ur.trans gr (by decide) (by decide),fun a => (gm a).trans (um a)⟩
theorem next_coset (hc : Placed im l) (hp : s.pc = 0x3754) (tag : s.getReg .x2 = descriptor l)
    (idx : s.getReg .x7 = w j) (hj : j < cosets l) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = resume l (j+1) ∧ t.getReg .x7 = w (j+1) ∧
      t.getReg .x5 = w (cosets l) ∧ RegsPreserved [.x5,.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have bound : cosets l ≤ 22 := by fin_cases l <;> decide
  have add : s.getReg .x7 + 1#64 = w (j+1) := by
    change s.getReg .x7 + w 1 = _
    rw [idx,w,w,bv_ofNat_add]
  have atEnd : s.getReg .x7 + 1#64 = w (cosets l) ↔ j+1 = cosets l := by
    rw [add,← BitVec.toNat_inj,w,w,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
  let t := loopBackBlock.res.toState s
  have endVal : t.getReg .x5 = w (cosets l) := by
    simp only [t,Result.toState_getReg,loopBackBlock.res,RegFile.get,E.eval,BinOp.eval,tag]
    fin_cases l <;> rfl
  refine ⟨t,symRun_sound loopBackBlock hc.next s hp trivial,?_,add,endVal,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change (if s.getReg .x7 + 1#64 != t.getReg .x5 then (0x3768 : Word) else 0x37e0) = _
  simp only [endVal,bne_iff_ne,ne_eq,ite_not,resume,atEnd]
abbrev frame : List (Nat × Nat) := [(0x1000,0x1040),(0x40000,0xd4000)]
structure State (l : Fin 4) (ro X j : Nat) (sp : Word) (s : MachineState) : Prop where
  pos : s.pc = resume l j
  stack : s.getReg .x2 = sp
  desc : sp = descriptor l
  endVal : j = cosets l → s.getReg .x5 = w (cosets l)
  idx : s.getReg .x7 = w j
  base : s.getReg .x8 = w ro
  data : DataAt Ntt.data ro s
  input : ∀ i, Ntt.Prep.Input (l := l) (digits CosetNTT.P (D l) X) j i s
  starts : StartsAt l X j s
theorem room (hj : j < cosets l) : dst l j + 24*size l ≤ 0xd4000 := by
  have cap : size l * cosets l ≤ 22528 := by fin_cases l <;> decide
  have := Nat.mul_le_mul_left (size l) hj
  rw [Nat.mul_succ] at this
  unfold dst
  omega
private theorem next_starts {u v : MachineState} (hj : j < cosets l)
    (old : StartsAt l X j s)
    (m : ∀ p : Word, 0x50000 ≤ p.toNat → u.getMem p = s.getMem p)
    (cur : ∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = ⟨j,hj⟩ →
      NodeAt u (w (ptr (CosetNTT.place x).2)) (startOf l (coefsOf (CosetNTT.Clip.D l) X) x.1 x.2))
    (f : MemEqOutside [(dst l j,dst l j+24*size l)] u v)
    (copy : ∀ i < size l, Ntt.cell v (w (dst l j+24*i)) = Ntt.cell u (w (ptr i))) :
    StartsAt l X (j+1) v := by
  have limit := room hj
  unfold dst at limit
  have prev : StartsAt l X j u := by
    intro x hx
    have pos : 0 < size l := by fin_cases l <;> decide
    have low : CosetNTT.ix x < size l*j := by
      rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp hx
    have h := old x hx
    unfold NodeAt
    rw [m,m,m] <;> first | exact h | (simp only [bv_ofNat_add,BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
  apply StartsAt.append (l := l) (s := u) ⟨j,hj⟩ prev _ cur
  · intro i hi
    change Ntt.cell v (w (0x50000 + 24*(size l*j+i))) = _
    rw [show 0x50000 + 24*(size l*j+i) = dst l j+24*i by unfold dst; omega]
    exact copy i hi
  · intro a ha hb
    change a < dst l j at hb
    apply f
    simp only [List.forall_mem_singleton,dst] at hb ⊢
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
variable {sp : Word}
theorem scatter (hc : Placed im l) (hj : j < cosets l) (hp : s.pc = 0x3730)
    (src : s.getReg .x6 = w 0x48000) (stop : s.getReg .x5 = w (ptr (size l)))
    (out : s.getReg .x28 = w (dst l j)) :
    ∃ t, Steps im s (9*size l) (9*size l) t ∧ t.pc = 0x3754 ∧
      RegsPreserved TreeT.Scatter.regs s t ∧ MemEqOutside [(dst l j,dst l j+24*size l)] s t ∧
      ∀ i < size l, Ntt.cell t (w (dst l j+24*i)) = Ntt.cell s (w (ptr i)) := by
  have pos : 0 < size l := by fin_cases l <;> decide
  have lim := room hj
  have sz := Ntt.Pass.size_bound l
  have eq : size l - 1 + 1 = size l := by omega
  have run := TreeT.Scatter.loop hc.move (size l - 1) hp src out
    (by rw [eq]; exact stop) (by decide) (by unfold dst; omega)
    (by unfold dst; omega) (by unfold MEMORY_BYTES; omega)
  rw [eq,show (0x37ac : Word) + 36 = 0x37d0 by rfl] at run
  exact run
theorem coset_run (hc : Placed im l) (addr : Keygen.Table ro) (hj : j < cosets l)
    (h : State l ro X j sp s) :
    ∃ t n, Steps im s n (Ntt.transformCycles l j + (9*size l+27)) t ∧
      MemEqOutside frame s t ∧ State l ro X (j+1) sp t := by
  obtain ⟨a,sa,ap,ra,len,count,coset,table,ar,am⟩ :=
    ntt_call hc (h.pos.trans (if_neg (by omega))) (h.stack.trans h.desc) h.base h.idx
  have load : Ntt.Prep.Loaded ro a := Ntt.Prep.loaded_of_data addr.aligned
    ((by decide : 0x4e000 ≤ 0x100000).trans addr.above) addr.bound
    (fun i hi => (am _).trans (h.data i (by rwa [Ntt.data_length])))
  obtain ⟨b,ab,bp,br,bm,inp,cur⟩ := Ntt.transform_start_run hc.core (l := l) X ⟨j,hj⟩
    ap ((ar _ (by decide)).trans h.base) load len count coset table
    (fun i => (h.input i).same am)
  rw [ra,show (0x370c : Word) &&& ~~~1#64 = 0x370c by fin_cases l <;> rfl] at bp
  have bj : b.getReg .x7 = w j :=
    (br _ (by decide)).trans ((ar _ (by decide)).trans h.idx)
  have tag : b.getReg .x2 = descriptor l :=
    (br _ (by decide)).trans ((ar _ (by decide)).trans (h.stack.trans h.desc))
  obtain ⟨u,bu,up,src,stop,out,ur,um⟩ := copy_base hc bp bj tag
  obtain ⟨v,uv,vp,vr,vm,copied⟩ := scatter hc hj up src stop out
  obtain ⟨t,vt,tp,tj,last,tr,tm⟩ := next_coset hc vp
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans tag))
    ((vr _ (by decide)).trans ((ur _ (by decide)).trans bj)) hj
  have mt : MemEqOutside [(dst l j,dst l j+24*size l)] b t :=
    fun p hp => (tm p).trans ((vm p hp).trans (um p))
  have sz := Ntt.Pass.size_bound l
  have dc := (Ntt.Prep.dBound l).1
  have bound := room hj
  have sub : MemEqOutside [(0x44000,0x4e000)] s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    simp only [Ntt.Prep.frame,Ntt.Prep.coef,TreeField.coefBase,Ntt.Pass.slab,ptr,
      List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢
    omega
  have fr : MemEqOutside frame s t := by
    intro p hp
    refine (mt p ?_).trans (sub p ?_) <;>
      simp only [frame,dst,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢ <;>
      unfold dst at bound <;> omega
  have keep : ∀ r ∈ [Reg.x2,Reg.x8], t.getReg r = s.getReg r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [tr,vr,ur,br,ar] <;> decide
    · obtain rfl := List.mem_singleton.mp hr
      rw [tr,vr,ur,br,ar] <;> decide
  refine ⟨t,_,((((sa.trans ab).trans bu).trans uv).trans vt).of_eq rfl ?_,fr,
    tp,(keep _ (by decide)).trans h.stack,h.desc,fun _ => last,tj,(keep _ (by decide)).trans h.base,?_,?_,?_⟩
  · change 8 + Ntt.transformCycles l j + 15 + 9*size l + 4 = _
    omega
  · apply addr.keep h.data
    intro p hp
    apply fr
    have := addr.above
    simp [frame]; omega
  · intro i
    apply (inp i).keep
    intro hi
    apply Ntt.cell_preserved (by unfold Ntt.Prep.coef TreeField.coefBase MEMORY_BYTES; omega) mt
    simp only [List.forall_mem_singleton,Ntt.Prep.coef,TreeField.coefBase,dst]; omega
  · apply next_starts hj h.starts (u := b) _ cur mt
    · intro i hi
      have c := copied i hi
      simp only [Ntt.cell,tm,um] at c ⊢
      exact c
    · intro p hp
      apply sub
      simp only [List.forall_mem_singleton]; omega
def elapsed (l : Fin 4) : Nat → Nat
  | 0 => 0
  | n+1 => elapsed l n + ((if n = 0 then (![347783,774629,347133,348358] : Fin 4 → Nat) l
      else (![389705,860528,385493,393431] : Fin 4 → Nat) l) + (9*size l+27))
theorem cosets_run (hc : Placed im l) (addr : Keygen.Table ro)
    (init : State l ro X 0 sp s) (n : Nat) (hn : n ≤ cosets l) :
    ∃ t k, Steps im s k (elapsed l n) t ∧ MemEqOutside frame s t ∧ State l ro X n sp t := by
  induction n with
  | zero => exact ⟨s,0,Steps.refl _,fun _ _ => rfl,init⟩
  | succ n ih =>
    obtain ⟨u,k,su,um,st⟩ := ih (by omega)
    obtain ⟨t,m,ut,tm,next⟩ := coset_run hc addr hn st
    refine ⟨t,k+m,(su.trans ut).of_eq rfl ?_,fun p hp => (tm p hp).trans (um p hp),next⟩
    rw [Ntt.transform_cycles,elapsed]
theorem reset_run (hc : Placed im l) (tag : s.getReg .x2 = descriptor l) (hp : s.pc = (0x36e4 : Word))
    (reg : s.getReg .x3 = w ro) (d : DataAt Ntt.data ro s)
    (coeff : TreeField.CoefficientsAt s 0 (coefsOf (CosetNTT.Clip.D l) X)) :
    ∃ t, Steps im s 2 2 t ∧ (∀ a, t.getMem a = s.getMem a) ∧ State l ro X 0 (s.getReg .x2) t := by
  have run := symRun_sound resetCodeBlock hc.reset s hp trivial
  have mem := SymState.memEq_of_nil (st := resetCodeBlock.res.st) rfl s (resetCodeBlock.res.pc.eval s)
  refine ⟨_,run,mem,?_,rfl,tag,?_,rfl,reg,fun i hi => (mem _).trans (d i hi),?_,StartsAt.empty⟩
  · fin_cases l <;> rfl
  · intro h; exfalso; revert h; fin_cases l <;> decide
  · intro i hi
    rw [if_pos rfl]
    rw [CosetNTT.coefsOf_eq] at coeff
    have h := coeff i (by rw [List.length_ofFn]; exact hi)
    rw [Nat.zero_add,List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hi),List.getElem_ofFn] at h
    exact h
def afterCost (l : Fin 4) := 1+4+(TreeField.conversionCycles l - 4)+1+2+elapsed l (cosets l)
theorem convert_cosets (hc : Placed im l) (addr : Keygen.Table ro)
    (raw : s.getReg .x21 = w (32 * TreeField.prfCalls l)) (tag : s.getReg .x2 = descriptor l)
    (hp : s.pc = coefPrfEntry+92) (ra : s.getReg .x1 = (0x36d4 : Word)) (reg : s.getReg .x3 = w ro)
    (d : DataAt Ntt.data ro s) {as : List (BitVec 256)}
    (answers : TreeField.PrfAnswers s 0 as) (len : as.length = TreeField.prfCalls l) :
    ∃ t n, Steps im s n (afterCost l) t ∧ MemEqOutside frame s t ∧
      State l ro (S2795.joinAns as) (cosets l) (s.getReg .x2) t := by
  have r := Steps.of_ret hc.ret 0 rfl s (by simpa using hp)
  rw [ra,show (0x36d4 : Word) &&& ~~~1#64 = (0x36d4 : Word) by fin_cases l <;> rfl] at r
  obtain ⟨a,sa,ap,ret,stop,count,ar,am⟩ := convert_call (s := s.setPC ((0x36d4 : Word))) hc rfl raw tag
  have ans : TreeField.PrfAnswers a 0 as := by
    intro i hi
    have old := answers i hi
    simp only [am]
    exact old
  obtain ⟨b,ab,bp,br,coeff,bm⟩ := ans.convert_driver l stop count hc.fixed hc.sharedDigit ap len
  have back := Steps.of_ret hc.back 0 rfl b (by simpa using bp)
  rw [br _ (by decide),ret,show (0x36e4 : Word) &&& ~~~1#64 = (0x36e4 : Word) by fin_cases l <;> rfl] at back
  have sub : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    have cap : TreeField.coefficients l ≤ 627 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase,TreeField.coefBase] at hp ⊢
    omega
  have d' := addr.keep d (t := b) fun p hp => sub p (by
    simp [frame]; have := addr.above; omega)
  have x3 : b.getReg .x3 = w ro := (br _ (by decide)).trans ((ar _ (by decide)).trans reg)
  obtain ⟨u,bu,um,init⟩ := reset_run (s := b.setPC ((0x36e4 : Word))) hc ((br .x2 (by decide)).trans ((ar _ (by decide)).trans tag)) rfl x3 d' coeff
  have stack : (b.setPC ((0x36e4 : Word))).getReg .x2 = s.getReg .x2 :=
    (br .x2 (by decide)).trans (ar _ (by decide))
  rw [stack] at init
  obtain ⟨t,n,ut,tm,st⟩ := cosets_run hc addr init _ le_rfl
  exact ⟨t,_,((((r.trans sa).trans ab).trans back).trans bu).trans ut,
    fun p h => (tm p h).trans ((um p).trans (sub p h)),st⟩
private theorem ordinary_bound {k c : Nat} (run : Steps im s k c t) : k ≤ c := by
  induction run with
  | refl => exact le_rfl
  | @step _ _ _ i _ _ _ _ _ ih =>
    have h : 1 ≤ instructionCycles i := by unfold instructionCycles; split <;> decide
    omega
def cycles (l : Fin 4) := 7 + (17 + 135*TreeField.prfCalls l) + (afterCost l + 3)
theorem prices (l : Fin 4) :
    cycles l = (![17019605,55672063,15518924,17317220] : Fin 4 → Nat) l := by
  rw [cycles,afterCost,TreeField.conversion_cycles]
  fin_cases l <;> rfl
def steps (l : Fin 4) := 7 + (17 + 6*TreeField.prfCalls l) + (afterCost l + 3)
def Matrix (l : Fin 4) (cs : List Nat) (s : MachineState) :=
  ∀ i < htN l, ∀ c < htL l, NodeAt s (w (TreeT.leafSrc l i + 24*c)) (startOf l cs i c)
theorem matrix (h : StartsAt l X (cosets l) s) :
    Matrix l (coefsOf (CosetNTT.Clip.D l) X) s := by
  intro i hi c hc
  apply h.row ⟨i,hi⟩
  have eq : (Fold91.row91 l).size = htL l := by fin_cases l <;> rfl
  rwa [eq]
theorem starts_run (hc : Placed im l) (conf : CodeAt im (pc l) (params l)) (stack : s.getReg .x2 = 0xfa0000) (addr : Keygen.Table ro)
    (d : DataAt Ntt.data ro s) (hp : s.pc = pc l) (base : s.getReg .x3 = w ro)
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    SimRun im s (PairedVerify.NewRow.coefsM seed l tree) (steps l) fun t cs c =>
      t.pc = pc l 56 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
      Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l := by
  obtain ⟨a,sa,ap,ra,header,count,raw,tag,ar,am⟩ := launch_run hc conf hp
  have main := TreeField.prf_run hc.prf l tree seed a ap header
    ((ar _ (by decide)).trans tr) count ((am _).trans lo) ((am _).trans hi)
  refine SimRun.then_steps_var (M := afterCost l + 3) (SimRun.steps_then sa main) ?_
  rintro b cs c ⟨c',⟨bp,br,⟨as,len,ans,csEq⟩,bm,costEq⟩,_,totalEq⟩ _
  have f : MemEqOutside frame s b := by
    intro p hp
    refine (bm p ?_).trans (am _)
    have cap : TreeField.prfCalls l ≤ 315 := by fin_cases l <;> decide
    simp [frame,TreeField.rawBase] at hp ⊢
    omega
  have data := addr.keep d (t := b) fun p hp => f p (by
    simp [frame]; have := addr.above; omega)
  obtain ⟨t,n,bt,tm,st⟩ := convert_cosets hc addr ((br _ (by decide)).trans raw) ((br _ (by decide)).trans tag) bp ((br _ (by decide)).trans ra)
    ((br _ (by decide)).trans ((ar _ (by decide)).trans base)) data ans len
  have finish := symRun_sound restoreBlock hc.done t (st.pos.trans (if_pos rfl)) trivial
  have target : (restoreBlock.res.toState t).pc = pc l 56 := by
    have eq := st.endVal rfl
    simp only [Result.toState_pc,restoreBlock.res,E.eval,BinOp.eval,CmpOp.eval,eq]
    fin_cases l <;> rfl
  rw [totalEq,costEq,csEq]
  refine ⟨n+3,afterCost l+3,_,Nat.add_le_add_right (ordinary_bound bt) 3,bt.trans finish,
    target,stack.symm,fun p h => (tm p h).trans (f p h),?_,rfl,
    by simp [ExecCost.add,TreeField.prfCost],by simp [ExecCost.add,TreeField.prfCost]⟩
  exact matrix st.starts
theorem placed (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length%16 = 0)
    (h : CodeAt (convertImage body extra) 0x3744 block) :
    Placed (convertImage body extra) l := by
  exact ⟨(Link.linked (conversions body) extra he ha).1,coefPrf_code (conversions body) extra,
    coefPrf_ret (conversions body) extra,coefConvert_init body extra,coefConvert_digits body extra,
    coefConvert_ret body extra,CodeAt.sub h 0 3 (by decide),CodeAt.sub h 3 4 (by decide),
    CodeAt.sub h 7 2 (by decide),CodeAt.sub h 9 8 (by decide),CodeAt.sub h 17 4 (by decide),
    CodeAt.sub h 21 5 (by decide),CodeAt.sub h 26 9 (by decide),CodeAt.sub h 35 4 (by decide),
    CodeAt.sub h 39 3 (by decide)⟩
theorem data_layout (body : List (BitVec 32)) (extra : List Byte)
    (he : extra.length ≤ 63776) (ha : extra.length%16 = 0) :
    Keygen.Table (dataBase (convertImage body extra)) ∧
    dataBase (convertImage body extra) + (convertImage body extra).data.length = MEMORY_BYTES := by
  have len : (convertImage body extra).data.length = 74624+extra.length+1728+32+50032 := by
    change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)).length = _
    simp only [List.length_append,List.length_replicate,Ntt.data_length,fTables_length,
      show offerBytes.length = 32 from rfl,verifyData_length]
    omega
  simp only [dataBase,len,MEMORY_BYTES]
  exact ⟨⟨by omega,by omega,by unfold MEMORY_BYTES; omega⟩,by omega⟩
theorem ntt_data (body : List (BitVec 32)) (extra : List Byte)
    (h : DataAt (convertImage body extra).data ro s) : DataAt Ntt.data ro s := by
  change DataAt (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)) ro s at h
  intro i hi
  have len := Ntt.data_length
  have read := h i (by simp only [List.length_append]; omega)
  rw [List.append_assoc,List.append_assoc,Machine.drop_take_left (by omega)] at read
  exact read
open Sr.UO.Retry
open Sr.Packed
shrincs_block topJump := symRun {} [finishTop] 0x37f0#64 1
theorem top_scatter (hc : Placed im 3) (conf : CodeAt im (pc 3) (params 3)) (stack : s.getReg .x2 = 0xfa0000) (jump : CodeAt im (pc 3 56) [finishTop])
    (addr : Keygen.Table ro) (d : DataAt Ntt.data ro s)
    (tables : Survive.RodataAt s) (book : DataAt (Setup.book 3) (Lower.addr 3) s)
    (hp : s.pc = pc 3) (base : s.getReg .x3 = w ro) (tr : s.getReg .x18 = 0)
    (seed : BitVec 128) (lo : s.getMem 16 = seed.extractLsb' 0 64)
    (hi : s.getMem 24 = seed.extractLsb' 64 64) :
    Lower.Scatter im s seed (steps 3+1) := by
  refine (starts_run hc conf stack addr d hp base 0 tr seed lo hi).then_steps_var ?_
  rintro t cs c ⟨pos,stack,fr,st,cyc,blocks,_⟩ _
  have run := symRun_sound topJump jump t pos trivial
  refine ⟨1,1,_,le_rfl,run,rfl,stack,?_,?_,?_,?_,?_,blocks.le⟩
  · intro p out
    apply fr
    simp [SFit.treeFrame,frame] at out ⊢
    omega
  · intro i hi c hc
    have cell := st i hi c hc
    change NodeAt t (w (Fold91.Trace.TopLoop.src i+24*c)) _
    rw [show Fold91.Trace.TopLoop.src i = TreeT.leafSrc 3 i by
      change 0x50000+528*i = 0x50000+24*(i*22); omega]
    exact cell
  · intro i hi
    rw [verifyData_length] at hi
    refine (fr _ ?_).trans (tables i (by rwa [verifyData_length]))
    simp only [frame,RO_FOLD_ODD,bv_ofNat_toNat_of_lt (by omega : 0xff3c90+8*i < 2^64)]
    simp; omega
  · intro i hi
    refine (fr _ ?_).trans (book i hi)
    change 8*i < 864 at hi
    rw [show Lower.addr 3 = 0xff3250 from rfl,bv_ofNat_toNat_of_lt (by omega)]
    simp [frame]; omega
  · change c.cycles + 1 + 62887064 ≤ SFit.fresh 3
    rw [cyc,prices]
    decide
def drivers (exit : Fin 3 → BitVec 32) (moved rest : List (BitVec 32)) :=
  block ++ ([exit 0] ++ (payload ++ (((moved ++ List.replicate 51 19).take 50) ++ rest)))
def boot : List (BitVec 32) := [0x00010193#32,0x00fa0137#32,0x00000913#32,0xb15fd06f#32]
abbrev bootJump := 0x2850106f#32
structure Parts where
  scan : List (BitVec 32)
  batch : List (BitVec 32)
  fail : BitVec 32
  win : BitVec 32
  stop : BitVec 32
  exitWord : BitVec 32
  rest : List (BitVec 32)
  extra : List Byte
  moved : List (BitVec 32) := []
namespace Parts
variable (p : Parts)
def exit (_ : Fin 3) := p.exitWord
def batchTail := drivers p.exit p.moved (boot ++ p.rest)
def tail := Sr.TopE.Select.codeW 0x920ff06f#32 0x00000013#32 p.batchTail
def runtime := Lower.image p.scan p.batch bootJump p.fail p.win p.tail p.extra
def suffix := (((p.extra ++ Lower.books) ++ fTables) ++ (offerBytes ++ verifyData))
def put {α : Type} (l : List α) (i : Nat) (vs : List α) : List α :=
  l.take i ++ (vs ++ l.drop (i + vs.length))
theorem put_get {α : Type} {l vs : List α} {i k : Nat} (hd : k < i ∨ i + vs.length ≤ k) (hk : k < l.length) :
    (put l i vs)[k]? = l[k]? := by
  unfold put
  rcases hd with hd | hd
  · rw [List.getElem?_append_left (by simp <;> omega)]; simp [hd]
  · rw [List.getElem?_append_right (by simp <;> omega), List.getElem?_append_right (by simp <;> omega)]
    simp [List.getElem?_drop]; congr 1; omega
theorem put_prefix {α : Type} {l ws vs : List α} {i j : Nat} (h : ws <+: l.drop j)
    (hd : j + ws.length ≤ i ∨ i + vs.length ≤ j) : ws <+: (put l i vs).drop j := by
  rw [List.prefix_iff_eq_take] at h ⊢
  have hl : ws.length ≤ l.length - j := by have := congrArg List.length h; simp at this; omega
  rw [h]; apply List.ext_getElem?; intro k
  simp only [List.getElem?_take, List.getElem?_drop, List.length_take, List.length_drop]
  by_cases hk : k < min ws.length (l.length - j)
  · have hk' : k < ws.length := by omega
    simp only [hk, hk', if_true]; rw [put_get (by omega) (by omega)]
  · simp only [hk, if_false]; rw [if_neg (by omega)]
theorem put_at_idx {α : Type} {l vs : List α} {i : Nat} (hi : i ≤ l.length) : vs <+: (put l i vs).drop i := by
  unfold put
  rw [List.drop_append_of_le_length (by simp <;> omega), List.drop_eq_nil_of_le (by simp <;> omega), List.nil_append]
  exact List.prefix_append _ _
theorem put_length {α : Type} {l vs : List α} {i : Nat} (hi : i + vs.length ≤ l.length) :
    (put l i vs).length = l.length := by unfold put; simp; omega
def packH2 : List (BitVec 32) := [0x000026b7#32, 0x00003e37#32, 0x0a0e0e13#32, 0x05070e93#32, 0x0006b503#32, 0x0086b583#32, 0x0106b303#32, 0x0395d393#32, 0x00731313#32, 0x0063e3b3#32, 0x007eb023#32, 0x00759593#32, 0x0075d593#32, 0x03900613#32, 0x1fd02fef#32, 0x02068693#32, 0x008e8e93#32, 0xfdc6e6e3#32, 0x3800306f#32]
def packH5 : List (BitVec 32) := [0x00008413#32, 0x010e3303#32, 0x020e3383#32, 0x3c033313#32, 0x1383b393#32, 0x00139393#32, 0x00736333#32, 0x00334313#32, 0x00068493#32, 0xd24ff06f#32]
def packH6 : List (BitVec 32) := [0x12800293#32, 0x025302b3#32, 0x00fd6f37#32, 0x005f0f33#32, 0x000f3503#32, 0x008f0f13#32, 0x00050663#32, 0x53402fef#32, 0xff1ff06f#32]
def packSeg4H : List (BitVec 32) := [0x4a068693#32, 0x02400713#32, 0x01000f6f#32, 0x04200713#32, 0x08700f13#32, 0x4340206f#32]
def packH9 : List (BitVec 32) := [0x00063583#32, 0x00863303#32, 0x02031313#32, 0x0065e5b3#32, 0x03400613#32, 0xb99fffef#32, 0x0107b023#32, 0x00040067#32]
def packRadLoop : List (BitVec 32) := [0x0006c503#32, 0x00051463#32, 0x26400513#32, 0x00063583#32, 0x1b001fef#32, 0xff860613#32, 0x00168693#32, 0xfff70713#32, 0xfe0710e3#32, 0x000f0067#32]
def rtAndH9 : List (BitVec 32) := BootPack.rtCode ++ packH9
theorem rtAndH9_len : rtAndH9.length = 32 := by rw [rtAndH9, List.length_append, BootPack.rtCode_len]; rfl
def hole1Pre : List (BitVec 32) :=
  Survive.sgCoreHead ++ (Survive.sgCoreTail ++ (ShrincsGolfCandidate.S2769.Machine.hlpPathLoop ++ packH2))
def hole1Code : List (BitVec 32) :=
  hole1Pre ++ (WDp.Dual.Sg.entrySg ++ (packH6 ++ (BootPack.buildAllDpCode ++ (packSeg4H ++ packRadLoop))))
def hole2Code : List (BitVec 32) :=
  BootPack.hole2DpExtCode ++ BootPack.copyWordsCode
def hole3Code : List (BitVec 32) :=
  BootPack.signFoldGlue2Code ++ (BootPack.dpChainCode ++ (BootPack.signLzGlue1PartB ++ (Mid.Unpack.code ++ (((Mid.Clip.code.eraseIdx 3).set 2 0x80551ce3#32) ++ packH5))))
theorem hole1Pre_len : hole1Pre.length = 56 := by decide +kernel
theorem hole1Code_len : hole1Code.length = 154 := by decide +kernel
theorem hole2Code_len : hole2Code.length = 89 := by decide +kernel
theorem hole3Code_len : hole3Code.length = 73 := by decide +kernel
def holeClear (a n : Nat) : Bool :=
  decide (0x1004 ≤ a) &&
    (decide (0x1470 ≤ a) || decide (a + 4 * n ≤ 0x1430)) &&
    (decide (0x15ec ≤ a) || decide (a + 4 * n ≤ 0x15c4)) &&
    (decide (0x1c20 ≤ a) || decide (a + 4 * n ≤ 0x19b8)) &&
    (decide (0x1dac ≤ a) || decide (a + 4 * n ≤ 0x1da8)) &&
    (decide (0x1e40 ≤ a) || decide (a + 4 * n ≤ 0x1e3c)) &&
    (decide (0x20b8 ≤ a) || decide (a + 4 * n ≤ 0x1f54)) &&
    (decide (0x22cc ≤ a) || decide (a + 4 * n ≤ 0x224c)) &&
    (decide (0x2420 ≤ a) || decide (a + 4 * n ≤ 0x23a4)) &&
    (decide (0x25c4 ≤ a) || decide (a + 4 * n ≤ 0x24a0))
/-- Lane D sign-only relink words: (new index, word) for every survivor whose
value changes under the 36-word deletion (control offsets, code constants,
dispatch/jalr immediates, s0 parameters C=28 bit3, THREAD predecessors,
TAIL jal, INVERT branches). Applied by List.set after patchCode puts;
length-preserving; shared keygen/verify lists untouched. -/
def relinkWords : List (Nat × BitVec 32) := [
  (0, 0x4100106f#32), (271, 0x28c0206f#32), (275, 0x27c0206f#32), (279, 0x26c0206f#32), (283, 0x25c0206f#32), (378, 0x6b90006f#32),
  (437, 0x1f80206f#32), (566, 0x499000ef#32), (591, 0x54d78e63#32), (593, 0x54028c63#32), (599, 0x0d8030ef#32), (601, 0x335a6663#32),
  (603, 0x7c00306f#32), (625, 0x3e80006f#32), (636, 0x3e40006f#32), (644, 0x2e0000ef#32), (645, 0x42c0006f#32), (673, 0x19102fef#32),
  (677, 0x3140306f#32), (691, 0x2c4000ef#32), (711, 0x580502e3#32), (712, 0x4cc02fef#32), (718, 0x179000ef#32), (720, 0x414000ef#32),
  (727, 0x3f8000ef#32), (729, 0x3f0000ef#32), (732, 0x141000ef#32), (734, 0x3dc000ef#32), (736, 0x3d4000ef#32), (740, 0x121000ef#32),
  (742, 0x3bc000ef#32), (744, 0x3b4000ef#32), (748, 0x4e4000ef#32), (753, 0x390000ef#32), (755, 0x4c8000ef#32), (757, 0x380000ef#32),
  (759, 0x2840306f#32), (765, 0x3d00206f#32), (770, 0x17801fef#32), (796, 0xda9ffaef#32), (802, 0xd91ffaef#32), (803, 0x4500106f#32),
  (813, 0x33c0106f#32), (821, 0x5280006f#32), (827, 0x5e00006f#32), (851, 0x00556e63#32), (856, 0x00556463#32), (857, 0xfedff06f#32),
  (866, 0xf60714e3#32), (874, 0xc11ff06f#32), (891, 0x01d66c63#32), (900, 0xb61ff0ef#32), (906, 0xec9ff0ef#32), (911, 0xbb9ff06f#32),
  (933, 0x7a00006f#32), (965, 0x8f9ff0ef#32), (971, 0x915ff0ef#32), (972, 0xf60d06e3#32), (980, 0xdb818067#32), (1038, 0x14c0206f#32),
  (1060, 0x3650206f#32), (1070, 0x5e80006f#32), (1125, 0x5d50106f#32), (1162, 0x0c50206f#32), (1164, 0x0d916263#32), (1167, 0x17c0106f#32),
  (1169, 0x0a316c63#32), (1170, 0x1700106f#32), (1200, 0xb9dfffef#32), (1205, 0x155020ef#32), (1212, 0xf28ff06f#32), (1214, 0x5f00206f#32),
  (1215, 0xba5ff1ef#32), (1229, 0x0880106f#32), (1231, 0x560010ef#32), (1322, 0x8acff0ef#32), (1323, 0x1910206f#32), (1342, 0xa5dff0ef#32),
  (1348, 0x3050216f#32), (1349, 0x4090006f#32), (1374, 0x80551ce3#32), (1382, 0xd00ff06f#32), (1392, 0xd44ff06f#32), (1393, 0xf1dff06f#32),
  (1395, 0xd26164e3#32), (1396, 0x30c0106f#32), (1398, 0x0a616663#32), (1399, 0x2ad0106f#32), (1406, 0x7110106f#32), (1414, 0xf01ff06f#32),
  (1416, 0xdd8fff6f#32), (1417, 0x7e40206f#32), (1419, 0x6e616863#32), (1420, 0x3490006f#32), (1440, 0x1840106f#32), (1441, 0x1f50206f#32),
  (1446, 0x32408093#32), (1447, 0x4510006f#32), (1449, 0x32408093#32), (1450, 0x2d10006f#32), (1451, 0xa0dff06f#32), (1501, 0x2380006f#32),
  (1503, 0x18030463#32), (1504, 0x18038263#32), (1507, 0x1780006f#32), (1550, 0x7300006f#32), (1552, 0x1010206f#32), (1560, 0x7b10006f#32),
  (1585, 0xb1cff06f#32), (1592, 0xda8ff06f#32), (1593, 0x0e00006f#32), (1595, 0x0d80006f#32), (1596, 0xe1dff06f#32), (1597, 0x0d00006f#32),
  (1598, 0xe21ff06f#32), (1599, 0x0c80006f#32), (1600, 0xe19ff06f#32), (1614, 0x508000ef#32), (1631, 0x220b10e3#32), (1641, 0x1e50006f#32),
  (1642, 0x2e40206f#32), (1646, 0x1290006f#32), (1647, 0x0080006f#32), (1648, 0xd75ff06f#32), (1650, 0x00847393#32), (1682, 0xfe840267#32),
  (1685, 0x00847393#32), (1686, 0x0033d393#32), (1689, 0x04685e63#32), (1721, 0xee6812e3#32), (1731, 0x64d0176f#32), (1740, 0xd8cff06f#32),
  (1761, 0x7a50106f#32), (1764, 0x5100106f#32), (1769, 0x934ff06f#32), (1806, 0x47008093#32), (1845, 0x32408093#32), (1846, 0x5e00006f#32),
  (1854, 0xb19ff0ef#32), (1857, 0x5840006f#32), (1862, 0x6840006f#32), (1872, 0x20737c63#32), (1903, 0x46400fef#32), (1904, 0x0580006f#32),
  (1907, 0x46c0006f#32), (1908, 0x46800fef#32), (1909, 0x4a40006f#32), (1918, 0x5510106f#32), (1922, 0x3540106f#32), (1925, 0x5350106f#32),
  (1932, 0xe062e8e3#32), (1933, 0xf0629ee3#32), (1934, 0xe15ff0ef#32), (1935, 0xe59ff06f#32), (2005, 0xc2028067#32), (2008, 0xf41fe1ef#32),
  (2009, 0xb9cff06f#32), (2011, 0x04500f6f#32), (2016, 0x02d00f6f#32), (2020, 0x01d00f6f#32), (2021, 0x5310106f#32), (2022, 0x0b10006f#32),
  (2024, 0x65c0106f#32), (2043, 0x879ff0ef#32), (2056, 0x939fe06f#32), (2072, 0xa0840413#32), (2084, 0x4c9010ef#32), (2086, 0xfa490913#32),
  (2090, 0xfb4400e7#32), (2102, 0x7780006f#32), (2118, 0x9d5ff06f#32), (2127, 0xe7dfe06f#32), (2130, 0xef4ff06f#32), (2151, 0x88737863#32),
  (2187, 0xb80e1ce3#32), (2208, 0x30d007ef#32), (2215, 0xd74ff0ef#32), (2221, 0x3490006f#32), (2222, 0x30d007ef#32), (2234, 0x56d0006f#32),
  (2247, 0xb6cff06f#32), (2253, 0x3fd00eef#32), (2254, 0x33800eef#32), (2255, 0x0700006f#32), (2265, 0x8bcff0ef#32), (2267, 0x530000ef#32),
  (2278, 0x971ff06f#32), (2282, 0x63c0006f#32), (2283, 0xa7cff06f#32), (2285, 0xe8dfe06f#32), (2286, 0xa00c0863#32), (2297, 0x4800006f#32),
  (2304, 0x08c000ef#32), (2305, 0x9c089263#32), (2306, 0x224000ef#32), (2315, 0x42540863#32), (2336, 0x23c0006f#32), (2338, 0x94cff06f#32),
  (2411, 0x57458863#32), (2413, 0x15d00eef#32), (2432, 0x11100eef#32), (2438, 0xe71ff06f#32), (2442, 0xd99ff06f#32), (2481, 0xa40ff06f#32),
  (2484, 0xd0dfd0ef#32), (2488, 0xd91fd0ef#32), (2498, 0x8fdfd0ef#32), (2523, 0x8e0288e3#32), (2524, 0x04c0106f#32), (2537, 0x899ff0ef#32),
  (2538, 0xfe9fe06f#32), (2560, 0xc21fe06f#32), (2562, 0xc20800e3#32), (2563, 0xc05ff06f#32), (2566, 0x83828293#32), (2573, 0xce8ff06f#32),
  (2577, 0xe51fe06f#32), (2579, 0xb75ff06f#32), (2583, 0xc20d54e3#32), (2584, 0xe94ff06f#32), (2586, 0xb80d50e3#32), (2591, 0x005b6e63#32),
  (2596, 0xbfdff0ef#32), (2597, 0x4980106f#32), (2598, 0x2c40106f#32), (2614, 0xb89fd06f#32), (2643, 0x85dff06f#32), (2656, 0xc50ff06f#32),
  (2678, 0x55800eef#32), (2679, 0xc95ffeef#32), (2709, 0xd25fe06f#32), (2736, 0x36647e63#32), (2739, 0x3cc00def#32), (2743, 0x3bc00def#32),
  (2758, 0xa95ff06f#32), (2763, 0xac9ff06f#32), (2769, 0xaa028c63#32), (2771, 0xa80b1663#32), (2777, 0x92cfe06f#32), (2835, 0x10cf8f13#32),
  (2836, 0x0ecf8f93#32), (2837, 0x000d0463#32), (2838, 0x06061863#32), (2893, 0xf21ff06f#32), (2928, 0xde640a63#32), (2944, 0xa11fe0ef#32),
  (2945, 0x2dc0106f#32), (2952, 0xca0ff06f#32), (2953, 0xfb5fe06f#32), (2977, 0xa95ff06f#32), (2979, 0xa55ff06f#32), (2981, 0xc31ff06f#32),
  (2995, 0xdc0ff0ef#32), (3049, 0x9cdfd0ef#32), (3053, 0x415000ef#32), (3080, 0x951fd0ef#32), (3092, 0x8f0ff06f#32), (3105, 0xc35fd06f#32),
  (3110, 0x6b0000ef#32), (3114, 0xf2cff0ef#32), (3117, 0x3ad0006f#32), (3178, 0x16d0006f#32), (3228, 0x32c0006f#32), (3246, 0x0090006f#32),
  (3250, 0x980ff06f#32), (3312, 0x0740006f#32), (3332, 0x1b40006f#32), (3340, 0xa2dfd06f#32), (3393, 0x8dcfe06f#32), (3412, 0x8acfe06f#32),
  (3440, 0xe25ff06f#32), (3502, 0xb6dff0ef#32), (3505, 0xc00314e3#32), (3506, 0xc1dff06f#32), (3521, 0x9a0292e3#32), (3522, 0xdd4fe06f#32),
  (3537, 0x43030067#32), (3575, 0xfe4400e7#32), (3581, 0xff040413#32), (3582, 0xfe4400e7#32), (3616, 0xf2cfe06f#32), (3709, 0x91040413#32),
  (3719, 0x00840413#32), (3748, 0x826506e3#32), (3751, 0x806516e3#32), (3768, 0xf05fe06f#32), (3769, 0xb49fe0ef#32), (3770, 0x929fe06f#32),
  (3779, 0xe60e8c63#32), (3782, 0xc55fd06f#32), (3793, 0xff1fd06f#32), (3796, 0xd0030063#32), (3797, 0xcecff06f#32), (3798, 0xc44fe06f#32),
  (3839, 0x9f1fc06f#32), (3845, 0xf2cfeb6f#32), (3849, 0xf78fe06f#32), (3914, 0xba1fd06f#32), (3953, 0xa64fffef#32), (3958, 0xfc4fd06f#32),
  (3959, 0xb95fc0ef#32), (3966, 0xb79fc0ef#32), (3982, 0xc74fd06f#32), (3987, 0xd58fd0ef#32), (3990, 0xa3cfd0ef#32), (3991, 0xccdfc06f#32),
  (3993, 0xa30fd0ef#32), (4088, 0x85cfd06f#32), (4096, 0xa4cfd16f#32), (4099, 0x888fd0ef#32), (4100, 0xdb4fc06f#32), (4142, 0xf1cfe0ef#32),
  (4144, 0xfdcfe0ef#32), (4155, 0xba5fc06f#32), (4170, 0xa09fe06f#32), (4175, 0xe38fe06f#32), (4209, 0x9c5fd06f#32)]
def applyRelink (code : List (BitVec 32)) : List (BitVec 32) :=
  relinkWords.foldl (fun l p => l.set p.1 p.2) code
theorem foldl_set_length {l : List (Nat × BitVec 32)} {code : List (BitVec 32)} :
    (l.foldl (fun c p => c.set p.1 p.2) code).length = code.length := by
  induction l generalizing code with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons]; rw [ih, List.length_set]
theorem applyRelink_length {code : List (BitVec 32)} :
    (applyRelink code).length = code.length := foldl_set_length
theorem foldl_set_getElem?_preserve {l : List (Nat × BitVec 32)} {code : List (BitVec 32)}
    {i : Nat} {w : BitVec 32}
    (h : ∀ p ∈ l, p.1 = i → p.2 = w) (hc : code[i]? = some w) :
    (l.foldl (fun c p => c.set p.1 p.2) code)[i]? = some w := by
  induction l generalizing code with
  | nil => exact hc
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    by_cases hp : p.1 = i
    · have hi : i < code.length := by
        by_contra hlt
        rw [List.getElem?_eq_none_iff.mpr (by omega)] at hc
        simp at hc
      rw [hp, h p (by simp) hp]
      exact List.getElem?_set_self hi
    · rw [List.getElem?_set_ne (Ne.symm hp)]
      exact hc
theorem foldl_set_getElem? {l : List (Nat × BitVec 32)} {code : List (BitVec 32)}
    {i : Nat} {w : BitVec 32} (hmem : (i, w) ∈ l)
    (huniq : ∀ p ∈ l, p.1 = i → p.2 = w) (hlt : i < code.length) :
    (l.foldl (fun c p => c.set p.1 p.2) code)[i]? = some w := by
  induction l generalizing code with
  | nil => simp at hmem
  | cons p l ih =>
    simp only [List.foldl_cons, List.mem_cons] at hmem ⊢
    rcases hmem with rfl | hmem
    · exact foldl_set_getElem?_preserve
        (fun q hq => huniq q (List.mem_cons_of_mem _ hq)) (List.getElem?_set_self hlt)
    · exact ih hmem (fun q hq => huniq q (List.mem_cons_of_mem p hq))
        (by rwa [List.length_set])
theorem foldl_set_prefix_disjoint {l : List (Nat × BitVec 32)}
    {code block : List (BitVec 32)} {idx : Nat}
    (hdis : ∀ p ∈ l, p.1 < idx ∨ idx + block.length ≤ p.1)
    (hpre : block <+: code.drop idx) :
    block <+: (l.foldl (fun c p => c.set p.1 p.2) code).drop idx := by
  induction l generalizing code with
  | nil => exact hpre
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih (fun q hq => hdis q (List.mem_cons_of_mem p hq))
    rw [List.prefix_iff_eq_take] at hpre ⊢
    rw [hpre]
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_take, List.getElem?_drop]
    by_cases hk : k < block.length
    · simp only [hk, if_true]
      have hne : p.1 ≠ idx + k := by
        have hp := hdis p (by simp)
        omega
      rw [List.getElem?_set_ne hne]
    · simp only [hk, if_false]
theorem applyRelink_prefix_disjoint {code block : List (BitVec 32)} {idx : Nat}
    (hdis : ∀ p ∈ relinkWords, p.1 < idx ∨ idx + block.length ≤ p.1)
    (hpre : block <+: code.drop idx) :
    block <+: (applyRelink code).drop idx :=
  foldl_set_prefix_disjoint hdis hpre
theorem applyRelink_singleton {code : List (BitVec 32)} {i : Nat} {w : BitVec 32}
    (hmem : (i, w) ∈ relinkWords)
    (huniq : ∀ p ∈ relinkWords, p.1 = i → p.2 = w)
    (hlt : i < code.length) :
    [w] <+: (applyRelink code).drop i := by
  have hg : (applyRelink code)[i]? = some w := foldl_set_getElem? hmem huniq hlt
  rw [List.prefix_iff_eq_take]
  obtain ⟨a, l, hl⟩ : ∃ a l, (applyRelink code).drop i = a :: l := by
    cases hdrop : (applyRelink code).drop i with
    | nil =>
      rw [List.drop_eq_nil_iff, applyRelink_length] at hdrop
      omega
    | cons a l => exact ⟨a, l, rfl⟩
  rw [hl]
  simp only [List.length_singleton, List.take_one, List.head_cons]
  congr 1
  have h0 : ((applyRelink code).drop i)[0]? = some w := by
    simp only [List.getElem?_drop, Nat.add_zero]
    exact hg
  rw [hl] at h0
  simpa using h0
def patchCode (code : List (BitVec 32)) : List (BitVec 32) :=
  applyRelink (put (put (put (put (put (put (put (put (put (BootPack.signBootEntry :: code.drop 1)
    268 DpBoot.layerParams)
    369 BootPack.signFoldGlue1Code)
    622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32])
    981 hole2Code) 1171 rtAndH9) 1257 BootPack.pnExitCode) 1320 hole3Code)
def image : Image :=
  ⟨patchCode p.runtime.code, BootPack.signDisk⟩
def body := wotsBody Sr.UO.offerPre (fallbackMid p.scan p.batch)
    (Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0b80106f
      (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
        Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail)))))))))
theorem image_eq : p.runtime = convertImage p.body (p.extra ++ Lower.books) := rfl
structure MovedFits (xs : List (BitVec 32)) : Prop where
  le : xs.length ≤ 50
  size : 26 ≤ xs.length
  last : (xs.drop 19).take 3 = Twins.initReturn
  disp : (xs.drop 22).take 2 = Sr.TopE.Select.rootDisp
  load : (xs.drop 24).take 2 = Sr.TopE.Select.visitLoad
structure Fits : Prop where
  space : p.scan.length + p.batch.length = 53
  small : p.extra.length ≤ 60640
  align : p.extra.length % 16 = 0
  limit : 140012 + 4 * p.rest.length + p.extra.length < MAX_PROGRAM_BYTES
  words : 1351 ≤ p.rest.length
  stored : p.extra.length = 36016
  concrete : p.extra = Mid.Pack.pool
  sites : MovedFits p.moved
  r4 : (p.rest.drop 1311).take 20 = ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.SharedInit.whole
  r5 : (p.rest.drop 397).take 22 = Sr.TopE.Select.leftBodyP5
  r6 : (p.rest.drop 66).take 29 = Sr.TopE.Select.Fallback.C18.ownerHoleC
  r7 : (p.rest.drop 300).take 31 = Sr.Packed.sgS ++ [0xfe000893#32,0x9d1fe0ef#32,0x2e00106f#32]
  rOut : (p.rest.drop 144).take 5 = Sr.TopE.Select.buildDispatch
theorem length : p.tail.length = 329 + p.rest.length := by
  have hm : ((p.moved ++ List.replicate 51 19).take 50).length = 50 := by
    simp only [List.length_take,List.length_append,List.length_replicate]; omega
  simp only [tail,Lower.route,Sr.TopE.Select.codeW_length,batchTail,drivers,List.length_append,List.length_cons,
    List.length_nil,hm,show block.length = 42 from rfl,show payload.length = 36 from rfl,show boot.length = 4 from rfl]
  omega
theorem runtime_size (h : p.Fits) :
    p.runtime.byteSize = 140012 + 4 * p.rest.length + p.extra.length := by
  rw [runtime,Lower.size _ _ _ _ _ _ _ h.space,p.length]; omega
theorem runtime_valid (h : p.Fits) : p.runtime.Valid ⟨2753⟩ layout69 := by
  apply Lower.valid _ _ _ _ _ _ _ h.space h.small h.align
  rw [p.length]
  have := h.limit
  omega
theorem data_fit (h : p.Fits) :
    (p.extra ++ Lower.books).length ≤ 63776 ∧ (p.extra ++ Lower.books).length % 16 = 0 := by
  rw [List.length_append,Lower.books_length]
  have := h.small
  have := h.align
  omega
structure LinkAt (im : Image) (cl : Prop := Sr.UO.Clipped.Installed im) : Prop where
  lower : Lower.At im 0x3500 cl
  route : CodeAt im 0x3424 p.tail
  picker : CodeAt im 0x33b8 (Sr.TopE.Select.codeW 0x920ff06f#32 0x910ff06f#32 p.batchTail)
  children : CodeAt im 0x3740 [0x2240006f#32]
  transform : ∀ l, Placed im l
  lowerExit : ∀ l : Fin 3, CodeAt im (pc ⟨l.val,by omega⟩ 56) [p.exit l]
  topExit : CodeAt im (pc 3 56) [finishTop]
  extraCode : CodeAt im 0x3774 payload
  moved : CodeAt im 0x3804 p.moved
  entry : CodeAt im Sr.UO.startPC [bootJump]
  beginAt : CodeAt im 0x38cc boot
  rest : CodeAt im 0x38dc p.rest
theorem runtime_link (h : p.Fits) : p.LinkAt p.runtime True := by
  have hb : 1816 + p.tail.length < 2^32 := by
    have := h.limit
    rw [p.length]
    unfold MAX_PROGRAM_BYTES at this
    omega
  obtain ⟨low,_,_,_,enter,_,_,rt⟩ := Lower.linked p.scan p.batch bootJump p.fail p.win p.tail p.extra h.space hb
  have low' := low trivial
  have sel : CodeAt p.runtime 0x33b8 (Sr.TopE.Select.codeW 0x920ff06f#32 0x910ff06f#32 p.batchTail) := by
    have rt' : CodeAt p.runtime 0x3424 ([p.stop] ++ Sr.TopE.Select.codeW 0x920ff06f#32 0x910ff06f#32 p.batchTail) := rt
    exact (Fold91.split_code rt').2
  have pick : CodeAt p.runtime 0x33b8 (Sr.TopE.Select.codeW 0x920ff06f#32 0x910ff06f#32 p.batchTail) := sel
  obtain ⟨pre,next⟩ := Fold91.split_code sel
  change CodeAt p.runtime (0x3428+792) p.batchTail at next
  have sortSite : CodeAt p.runtime 0x348c Sr.CODE_sort :=
    CodeAt.sub pre 54 72 (by change 54 + 72 ≤ 198; decide)
  have low0 : Lower.At p.runtime 0x3500 True :=
    ⟨low'.folds,⟨⟨low'.search.enter,low'.search.body,sortSite⟩,low'.search.retry,low'.search.stub,low'.search.tr,low'.search.tr2⟩,
      low'.init,low'.call,low'.cache,low'.args,low'.top,low'.walk,low'.hop,low'.miss⟩
  obtain ⟨ch,start⟩ := Fold91.split_code next
  change CodeAt p.runtime 0x3740 [0x2240006f#32] at ch
  change CodeAt p.runtime 0x36c8 (drivers p.exit p.moved (boot ++ p.rest)) at start
  obtain ⟨core,q⟩ := Fold91.split_code start
  obtain ⟨ends,q⟩ := Fold91.split_code q
  obtain ⟨extraCode,q⟩ := Fold91.split_code q
  change CodeAt p.runtime 0x3804 _ at q
  obtain ⟨mv,last⟩ := Fold91.split_code q
  have hmv : ((p.moved ++ List.replicate 51 19).take 50).length = 50 := by
    simp only [List.length_take,List.length_append,List.length_replicate]; omega
  rw [Fold91.next,hmv] at last
  change CodeAt p.runtime 0x38cc _ at last
  have hmv' : CodeAt p.runtime 0x3804 p.moved := by
    have sub := CodeAt.sub mv 0 p.moved.length (by rw [hmv,Nat.zero_add]; exact h.sites.le)
    have eq : (((p.moved ++ List.replicate 51 19).take 51).drop 0).take p.moved.length = p.moved := by
      rw [List.drop_zero,List.take_take,Nat.min_eq_left h.sites.le,List.take_left' rfl]
    change CodeAt _ 0x3804 ((((p.moved ++ List.replicate 51 19).take 51).drop 0).take p.moved.length) at sub
    rwa [eq] at sub
  obtain ⟨bt,rest⟩ := Fold91.split_code last
  change CodeAt p.runtime 0x38dc _ at rest
  refine ⟨low0,rt,pick,ch,fun l => ?_,fun l => ?_,CodeAt.sub ends 1 1 (by simp),
    extraCode,hmv',enter,bt,rest⟩
  · rw [p.image_eq]
    exact placed _ _ (p.data_fit h).1 (p.data_fit h).2 core
  · fin_cases l <;> exact CodeAt.sub ends 0 1 (by simp)
theorem lengths (h : p.Fits) :
    p.runtime.code.length = 2615 + p.rest.length ∧ p.runtime.data.length = 165568 ∧
    p.suffix.length = 90944 := by
  have ss : p.suffix.length = 90944 := by
    simp only [suffix,List.length_append,h.stored,Lower.books_length,fTables_length,
      show offerBytes.length = 32 from rfl,verifyData_length]
  have dd : p.runtime.data = (Ntt.data ++ List.replicate 8 0) ++ p.suffix := by
    change (((Ntt.data ++ List.replicate 8 0) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) = _
    rw [List.append_assoc]
    rfl
  have sz := p.runtime_size h
  have n : p.runtime.data.length = 165568 := by
    rw [dd,List.length_append,List.length_append,Ntt.data_length,List.length_replicate,ss]
  refine ⟨?_,n,ss⟩
  rw [Image.byteSize,n,h.stored] at sz
  omega
theorem base_addr (h : p.Fits) : dataBase p.runtime = 0xfd7940 := by
  rw [dataBase,(p.lengths h).2.1]; rfl
theorem image_lengths (h : p.Fits) :
    p.image.code.length = 2615 + p.rest.length ∧ p.image.data.length = 1320 := by
  have hr := (p.lengths h).1
  have hw := h.words
  refine ⟨?_, BootPack.signDisk_len⟩
  have h0 : (BootPack.signBootEntry :: p.runtime.code.drop 1).length = 2615 + p.rest.length := by
    simp only [List.length_cons, List.length_drop, hr]; omega
  have h1 : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams).length = 2615 + p.rest.length :=
    (put_length (by rw [h0, DpBoot.layerParams_len]; omega)).trans h0
  have h2 : (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code).length = 2615 + p.rest.length :=
    (put_length (by rw [h1]; change 369 + 10 ≤ _; omega)).trans h1
  have h3 : (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code).length = 2615 + p.rest.length :=
    (put_length (by rw [h2, hole1Code_len]; omega)).trans h2
  have h4 : (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]).length = 2615 + p.rest.length :=
    (put_length (by rw [h3]; change 874 + 1 ≤ _; omega)).trans h3
  have h5 : (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]).length = 2615 + p.rest.length :=
    (put_length (by rw [h4]; change 911 + 1 ≤ _; omega)).trans h4
  have h6 : (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]) 981 hole2Code).length = 2615 + p.rest.length :=
    (put_length (by rw [h5, hole2Code_len]; omega)).trans h5
  have h7 : (put (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]) 981 hole2Code) 1171 rtAndH9).length = 2615 + p.rest.length :=
    (put_length (by rw [h6, rtAndH9_len]; omega)).trans h6
  have h8 : (put (put (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]) 981 hole2Code) 1171 rtAndH9) 1257 BootPack.pnExitCode).length = 2615 + p.rest.length :=
    (put_length (by rw [h7, BootPack.pnExitCode_len]; omega)).trans h7
  exact (put_length (by rw [h8, hole3Code_len]; omega)).trans h8
theorem image_base (h : p.Fits) : dataBase p.image = BootPack.signDiskBase := by
  unfold dataBase; rw [(p.image_lengths h).2]; decide
theorem byteSize (h : p.Fits) : p.image.byteSize = 11780 + 4 * p.rest.length := by
  unfold Image.byteSize
  rw [(p.image_lengths h).1, (p.image_lengths h).2]
  omega
theorem valid (h : p.Fits) : p.image.Valid ⟨2753⟩ layout69 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [p.byteSize h]
    have hlim := h.limit
    have hst := h.stored
    unfold MAX_PROGRAM_BYTES at hlim ⊢
    omega
  · intro b mem
    simp only [layoutBuffers,layout69,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> rw [p.image_base h] <;> decide
theorem lift_at {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (lo : holeClear a.toNat block.length = true) : CodeAt p.image a block := by
  simp only [holeClear, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at lo
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo, hLP⟩, h0⟩, hA⟩, hU1⟩, hU2⟩, hB⟩, hRT⟩, hPN⟩, hD⟩ := lo
  have halign : a.toNat % 4 = 0 := h.2.1
  set idx := (a.toNat - 0x1000) / 4 with hidx_def
  have hidx : 1 ≤ idx := by omega
  obtain ⟨k, hk⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
  have hp0 : block <+: (BootPack.signBootEntry :: p.runtime.code.drop 1).drop idx := by
    rw [hk, List.drop_succ_cons, List.drop_drop, Nat.add_comm 1 k, ← hk]
    exact h.2.2.2
  have hlLP : DpBoot.layerParams.length = 16 := DpBoot.layerParams_len
  have hl0 : BootPack.signFoldGlue1Code.length = 10 := rfl
  have hl1 : hole1Code.length = 154 := hole1Code_len
  have hl2 : hole2Code.length = 89 := hole2Code_len
  have hlRT : rtAndH9.length = 32 := rtAndH9_len
  have hlPN : BootPack.pnExitCode.length = 31 := BootPack.pnExitCode_len
  have hl3 : hole3Code.length = 73 := hole3Code_len
  have hpLP := put_prefix hp0 (i := 268) (vs := DpBoot.layerParams)
    (by rw [hlLP]; rcases hLP with hLP | hLP <;> [right; left] <;> omega)
  have hp1 := put_prefix hpLP (i := 369) (vs := BootPack.signFoldGlue1Code)
    (by rw [hl0]; rcases h0 with h0 | h0 <;> [right; left] <;> omega)
  have hp2 := put_prefix hp1 (i := 622) (vs := hole1Code)
    (by rw [hl1]; rcases hA with hA | hA <;> [right; left] <;> omega)
  have hp2a := put_prefix hp2 (i := 874) (vs := [0xc11ff06f#32])
    (by rcases hU1 with hU1 | hU1 <;> [right; left] <;> ((try simp only [List.length_singleton]); omega))
  have hp2b := put_prefix hp2a (i := 911) (vs := [0xbb9ff06f#32])
    (by rcases hU2 with hU2 | hU2 <;> [right; left] <;> ((try simp only [List.length_singleton]); omega))
  have hp3 := put_prefix hp2b (i := 981) (vs := hole2Code)
    (by rw [hl2]; rcases hB with hB | hB <;> [right; left] <;> omega)
  have hpRT := put_prefix hp3 (i := 1171) (vs := rtAndH9)
    (by rw [hlRT]; rcases hRT with hRT | hRT <;> [right; left] <;> omega)
  have hpPN := put_prefix hpRT (i := 1257) (vs := BootPack.pnExitCode)
    (by rw [hlPN]; rcases hPN with hPN | hPN <;> [right; left] <;> omega)
  have hp4 := put_prefix hpPN (i := 1320) (vs := hole3Code)
    (by rw [hl3]; rcases hD with hD | hD <;> [right; left] <;> omega)
  exact ⟨h.1, h.2.1, h.2.2.1, hp4⟩
theorem lift_at_disjoint {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (lo : holeClear a.toNat block.length = true)
    (hdis : ∀ q ∈ relinkWords, q.1 < (a.toNat - 0x1000) / 4 ∨
      (a.toNat - 0x1000) / 4 + block.length ≤ q.1) : CodeAt p.image a block := by
  simp only [holeClear, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at lo
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo, hLP⟩, h0⟩, hA⟩, hU1⟩, hU2⟩, hB⟩, hRT⟩, hPN⟩, hD⟩ := lo
  have halign : a.toNat % 4 = 0 := h.2.1
  set idx := (a.toNat - 0x1000) / 4 with hidx_def
  have hidx : 1 ≤ idx := by omega
  obtain ⟨k, hk⟩ : ∃ k, idx = k + 1 := ⟨idx - 1, by omega⟩
  have hp0 : block <+: (BootPack.signBootEntry :: p.runtime.code.drop 1).drop idx := by
    rw [hk, List.drop_succ_cons, List.drop_drop, Nat.add_comm 1 k, ← hk]
    exact h.2.2.2
  have hlLP : DpBoot.layerParams.length = 16 := DpBoot.layerParams_len
  have hl0 : BootPack.signFoldGlue1Code.length = 10 := rfl
  have hl1 : hole1Code.length = 154 := hole1Code_len
  have hl2 : hole2Code.length = 89 := hole2Code_len
  have hlRT : rtAndH9.length = 32 := rtAndH9_len
  have hlPN : BootPack.pnExitCode.length = 31 := BootPack.pnExitCode_len
  have hl3 : hole3Code.length = 73 := hole3Code_len
  have hpLP := put_prefix hp0 (i := 268) (vs := DpBoot.layerParams)
    (by rw [hlLP]; rcases hLP with hLP | hLP <;> [right; left] <;> omega)
  have hp1 := put_prefix hpLP (i := 369) (vs := BootPack.signFoldGlue1Code)
    (by rw [hl0]; rcases h0 with h0 | h0 <;> [right; left] <;> omega)
  have hp2 := put_prefix hp1 (i := 622) (vs := hole1Code)
    (by rw [hl1]; rcases hA with hA | hA <;> [right; left] <;> omega)
  have hp2a := put_prefix hp2 (i := 874) (vs := [0xc11ff06f#32])
    (by rcases hU1 with hU1 | hU1 <;> [right; left] <;> ((try simp only [List.length_singleton]); omega))
  have hp2b := put_prefix hp2a (i := 911) (vs := [0xbb9ff06f#32])
    (by rcases hU2 with hU2 | hU2 <;> [right; left] <;> ((try simp only [List.length_singleton]); omega))
  have hp3 := put_prefix hp2b (i := 981) (vs := hole2Code)
    (by rw [hl2]; rcases hB with hB | hB <;> [right; left] <;> omega)
  have hpRT := put_prefix hp3 (i := 1171) (vs := rtAndH9)
    (by rw [hlRT]; rcases hRT with hRT | hRT <;> [right; left] <;> omega)
  have hpPN := put_prefix hpRT (i := 1257) (vs := BootPack.pnExitCode)
    (by rw [hlPN]; rcases hPN with hPN | hPN <;> [right; left] <;> omega)
  have hp4 := put_prefix hpPN (i := 1320) (vs := hole3Code)
    (by rw [hl3]; rcases hD with hD | hD <;> [right; left] <;> omega)
  exact ⟨h.1, h.2.1, h.2.2.1, applyRelink_prefix_disjoint hdis hp4⟩
theorem lift_hi {a : Word} {block : List (BitVec 32)} (h : CodeAt p.runtime a block)
    (hi : 0x2608 ≤ a.toNat) : CodeAt p.image a block :=
  p.lift_at h (by simp [holeClear]; omega)
private theorem base_len_ge (h : p.Fits) : 4000 ≤ (BootPack.signBootEntry :: p.runtime.code.drop 1).length := by
  have hr := (p.lengths h).1
  have hw := h.words
  simp only [List.length_cons, List.length_drop, hr]; omega
theorem codeAt_entry (h : p.Fits) : CodeAt p.image 0x1000#64 [BootPack.signBootEntry] := by
  have h0 : 4000 ≤ (BootPack.signBootEntry :: p.runtime.code.drop 1).length := p.base_len_ge h
  have hp0 : [BootPack.signBootEntry] <+: (BootPack.signBootEntry :: p.runtime.code.drop 1).drop 0 := by
    simp [List.prefix_iff_eq_take]
  have hpLP := put_prefix hp0 (i := 268) (vs := DpBoot.layerParams) (by simp)
  have hp1 := put_prefix hpLP (i := 369) (vs := BootPack.signFoldGlue1Code) (by simp)
  have hp2 := put_prefix hp1 (i := 622) (vs := hole1Code) (by simp)
  have hp2a := put_prefix hp2 (i := 874) (vs := [0xc11ff06f#32]) (by simp)
  have hp2b := put_prefix hp2a (i := 911) (vs := [0xbb9ff06f#32]) (by simp)
  have hp3 := put_prefix hp2b (i := 981) (vs := hole2Code) (by simp)
  have hpRT := put_prefix hp3 (i := 1171) (vs := rtAndH9) (by simp)
  have hpPN := put_prefix hpRT (i := 1257) (vs := BootPack.pnExitCode) (by simp)
  have hp4 := put_prefix hpPN (i := 1320) (vs := hole3Code) (by simp)
  exact ⟨by decide, by decide, by decide, hp4⟩
theorem codeAt_layerParams (h : p.Fits) : CodeAt p.image 0x1430#64 DpBoot.layerParams := by
  have h0 := p.base_len_ge h
  have hpLP : DpBoot.layerParams <+: (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams).drop 268 :=
    put_at_idx (by omega)
  have hp1 := put_prefix hpLP (i := 369) (vs := BootPack.signFoldGlue1Code) (by rw [DpBoot.layerParams_len]; decide)
  have hp2 := put_prefix hp1 (i := 622) (vs := hole1Code) (by rw [DpBoot.layerParams_len]; decide)
  have hp2a := put_prefix hp2 (i := 874) (vs := [0xc11ff06f#32]) (by rw [DpBoot.layerParams_len]; decide)
  have hp2b := put_prefix hp2a (i := 911) (vs := [0xbb9ff06f#32]) (by rw [DpBoot.layerParams_len]; decide)
  have hp3 := put_prefix hp2b (i := 981) (vs := hole2Code) (by rw [DpBoot.layerParams_len]; decide)
  have hpRT := put_prefix hp3 (i := 1171) (vs := rtAndH9) (by rw [DpBoot.layerParams_len]; decide)
  have hpPN := put_prefix hpRT (i := 1257) (vs := BootPack.pnExitCode) (by rw [DpBoot.layerParams_len]; decide)
  have hp4 := put_prefix hpPN (i := 1320) (vs := hole3Code) (by rw [DpBoot.layerParams_len]; decide)
  exact ⟨by decide, by decide, by decide, hp4⟩
theorem convert_foldGlue1_at (h : p.Fits) : CodeAt p.image 0x15c4 BootPack.signFoldGlue1Code := by
  have h0 := p.base_len_ge h
  have hLP : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams).length ≥ 4000 := by
    rw [put_length (by rw [DpBoot.layerParams_len]; omega)]; exact h0
  have hp1 : BootPack.signFoldGlue1Code <+: (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code).drop 369 :=
    put_at_idx (by omega)
  have hp2 := put_prefix hp1 (i := 622) (vs := hole1Code) (by decide)
  have hp2a := put_prefix hp2 (i := 874) (vs := [0xc11ff06f#32]) (by decide)
  have hp2b := put_prefix hp2a (i := 911) (vs := [0xbb9ff06f#32]) (by decide)
  have hp3 := put_prefix hp2b (i := 981) (vs := hole2Code) (by decide)
  have hpRT := put_prefix hp3 (i := 1171) (vs := rtAndH9) (by decide)
  have hpPN := put_prefix hpRT (i := 1257) (vs := BootPack.pnExitCode) (by decide)
  have hp4 := put_prefix hpPN (i := 1320) (vs := hole3Code) (by decide)
  exact ⟨by decide, by decide, by decide, hp4⟩
theorem codeAt_hole1 (h : p.Fits) : CodeAt p.image 0x19b8#64 hole1Code := by
  have h0 := p.base_len_ge h
  have h1 : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams).length ≥ 4000 := by
    rw [put_length (by rw [DpBoot.layerParams_len]; omega)]; exact h0
  have h2 : (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code).length ≥ 4000 := by
    rw [put_length (by change 369 + 10 ≤ _; omega)]; exact h1
  have hp2 : hole1Code <+: (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code).drop 622 :=
    put_at_idx (by omega)
  have hp2a := put_prefix hp2 (i := 874) (vs := [0xc11ff06f#32]) (by rw [hole1Code_len]; decide)
  have hp2b := put_prefix hp2a (i := 911) (vs := [0xbb9ff06f#32]) (by rw [hole1Code_len]; decide)
  have hp3 := put_prefix hp2b (i := 981) (vs := hole2Code) (by rw [hole1Code_len]; decide)
  have hpRT := put_prefix hp3 (i := 1171) (vs := rtAndH9) (by rw [hole1Code_len]; decide)
  have hpPN := put_prefix hpRT (i := 1257) (vs := BootPack.pnExitCode) (by rw [hole1Code_len]; decide)
  have hp4 := put_prefix hpPN (i := 1320) (vs := hole3Code) (by rw [hole1Code_len]; decide)
  exact ⟨by decide, by decide, by decide, hp4⟩
theorem codeAt_sgHead (h : p.Fits) : CodeAt p.image 0x19b8#64 Survive.sgCoreHead :=
  (Fold91.split_code (Fold91.split_code (p.codeAt_hole1 h)).1).1
theorem codeAt_sgTail (h : p.Fits) : CodeAt p.image 0x19f4#64 Survive.sgCoreTail := by
  have r := (Fold91.split_code (Fold91.split_code (p.codeAt_hole1 h)).1).2
  rw [Fold91.next, show Survive.sgCoreHead.length = 15 from rfl] at r
  exact (Fold91.split_code r).1
theorem codeAt_pathLoop (h : p.Fits) : CodeAt p.image 0x1a18#64 ShrincsGolfCandidate.S2769.Machine.hlpPathLoop := by
  have r := (Fold91.split_code (Fold91.split_code (p.codeAt_hole1 h)).1).2
  rw [Fold91.next, show Survive.sgCoreHead.length = 15 from rfl] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show Survive.sgCoreTail.length = 9 from rfl] at r2
  exact (Fold91.split_code r2).1
theorem codeAt_sgEntry (h : p.Fits) : CodeAt p.image 0x1a98#64 WDp.Dual.Sg.entrySg := by
  have r := (Fold91.split_code (p.codeAt_hole1 h)).2
  rw [Fold91.next, hole1Pre_len] at r
  exact (Fold91.split_code r).1
theorem codeAt_packH2 (h : p.Fits) : CodeAt p.image 0x1a4c#64 packH2 := by
  have r := (Fold91.split_code (Fold91.split_code (p.codeAt_hole1 h)).1).2
  rw [Fold91.next, show Survive.sgCoreHead.length = 15 from rfl] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show Survive.sgCoreTail.length = 9 from rfl] at r2
  have r3 := (Fold91.split_code r2).2
  rw [Fold91.next, show ShrincsGolfCandidate.S2769.Machine.hlpPathLoop.length = 13 from rfl] at r3
  exact r3
theorem codeAt_packH6 (h : p.Fits) : CodeAt p.image 0x1b04#64 packH6 := by
  have r := (Fold91.split_code (p.codeAt_hole1 h)).2
  rw [Fold91.next, hole1Pre_len] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show WDp.Dual.Sg.entrySg.length = 27 from rfl] at r2
  exact (Fold91.split_code r2).1
theorem codeAt_buildAllDp (h : p.Fits) : CodeAt p.image 0x1b28#64 BootPack.buildAllDpCode := by
  have r := (Fold91.split_code (p.codeAt_hole1 h)).2
  rw [Fold91.next, hole1Pre_len] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show WDp.Dual.Sg.entrySg.length = 27 from rfl] at r2
  have r3 := (Fold91.split_code r2).2
  rw [Fold91.next, show packH6.length = 9 from rfl] at r3
  exact (Fold91.split_code r3).1
theorem codeAt_seg4H (h : p.Fits) : CodeAt p.image 0x1be0#64 packSeg4H := by
  have r := (Fold91.split_code (p.codeAt_hole1 h)).2
  rw [Fold91.next, hole1Pre_len] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show WDp.Dual.Sg.entrySg.length = 27 from rfl] at r2
  have r3 := (Fold91.split_code r2).2
  rw [Fold91.next, show packH6.length = 9 from rfl] at r3
  have r4 := (Fold91.split_code r3).2
  rw [Fold91.next, show BootPack.buildAllDpCode.length = 46 from rfl] at r4
  exact (Fold91.split_code r4).1
theorem codeAt_radLoop (h : p.Fits) : CodeAt p.image 0x1bf8#64 packRadLoop := by
  have r := (Fold91.split_code (p.codeAt_hole1 h)).2
  rw [Fold91.next, hole1Pre_len] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show WDp.Dual.Sg.entrySg.length = 27 from rfl] at r2
  have r3 := (Fold91.split_code r2).2
  rw [Fold91.next, show packH6.length = 9 from rfl] at r3
  have r4 := (Fold91.split_code r3).2
  rw [Fold91.next, show BootPack.buildAllDpCode.length = 46 from rfl] at r4
  have r5 := (Fold91.split_code r4).2
  rw [Fold91.next, show packSeg4H.length = 6 from rfl] at r5
  exact r5
theorem codeAt_append {im : Image} {a : Word} {xs ys : List (BitVec 32)}
    (hx : CodeAt im a xs) (hy : CodeAt im (a + BitVec.ofNat 64 (4 * xs.length)) ys)
    (hlt : a.toNat + 4 * (xs.length + ys.length) < 2 ^ 64) :
    CodeAt im a (xs ++ ys) := by
  refine ⟨hx.1, hx.2.1, by simp only [List.length_append]; omega, ?_⟩
  obtain ⟨r1, hr1⟩ := hx.2.2.2
  obtain ⟨r2, hr2⟩ := hy.2.2.2
  have hidx : ((a + BitVec.ofNat 64 (4 * xs.length)).toNat - 0x1000) / 4 =
      (a.toNat - 0x1000) / 4 + xs.length := by
    have ha1 := hx.1; have ha2 := hx.2.1; have ha3 := hx.2.2.1
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hidx, ← List.drop_drop, ← hr1, List.drop_append_of_le_length le_rfl,
    List.drop_eq_nil_of_le le_rfl, List.nil_append] at hr2
  rw [← hr1, ← hr2, ← List.append_assoc]
  exact List.prefix_append _ _
theorem codeAt_unrankCoreSg (h : p.Fits) : CodeAt p.image 0x1d90#64 Survive.unrankCoreSg := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq, convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap; omega
  have hm : (fallbackMid p.scan p.batch).length = 206 :=
    fallback_length p.scan p.batch (by rw [h.space])
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0b80106f
    (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
      Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail))))))))
  have hb' : Sr.UO.offerPre.length + 330 + post.length < 2 ^ 32 := by
    rw [← wots_length Sr.UO.offerPre (fallbackMid p.scan p.batch) post hm]; exact hb
  have hw := (wots_code (pre := Sr.UO.offerPre) (mid := fallbackMid p.scan p.batch)
    (post := post) (extra := p.extra ++ Lower.books) hm hb').unrank_wots
  have haddr : wotsBase Sr.UO.offerPre + 0x420#64 = 0x1d90#64 := by decide
  rw [haddr] at hw
  have hcore : CodeAt p.runtime 0x1d90#64 Survive.unrankCore := by rw [p.image_eq]; exact hw
  have h0l := p.base_len_ge h
  have hLPl : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams).length ≥ 4000 := by
    rw [put_length (by rw [DpBoot.layerParams_len]; omega)]; exact h0l
  have h1l : (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code).length ≥ 4000 := by
    rw [put_length (by change 369 + 10 ≤ _; omega)]; exact hLPl
  have h2l : (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code).length ≥ 4000 := by
    rw [put_length (by rw [hole1Code_len]; omega)]; exact h1l
  have h2al : (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]).length ≥ 4000 := by
    rw [put_length (by change 874 + 1 ≤ _; omega)]; exact h2l
  have hputsLen : 4000 ≤ (put (put (put (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1)
      268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32])
      981 hole2Code) 1171 rtAndH9) 1257 BootPack.pnExitCode) 1320 hole3Code).length := by
    have h1 := (p.image_lengths h).1
    have h2 := h.words
    unfold image patchCode at h1
    rw [applyRelink_length] at h1
    omega
  have hseg0 : CodeAt p.image 0x1d90#64 (Survive.unrankCore.take 6) :=
    p.lift_at_disjoint (CodeAt.sub hcore 0 6 (by decide)) (by decide) (by decide +kernel)
  have hj6 : CodeAt p.image 0x1da8#64 [0xc11ff06f#32] :=
    ⟨by decide, by decide, by decide,
      applyRelink_singleton (by decide +kernel) (by decide +kernel) (by omega)⟩
  have hseg1 : CodeAt p.image 0x1dac#64 ((Survive.unrankCore.drop 7).take 16) :=
    p.lift_at_disjoint (CodeAt.sub hcore 7 16 (by decide)) (by decide) (by decide +kernel)
  have hj23 : CodeAt p.image 0x1dec#64 [0x01d66c63#32] :=
    ⟨by decide, by decide, by decide,
      applyRelink_singleton (by decide +kernel) (by decide +kernel) (by omega)⟩
  have hseg2 : CodeAt p.image 0x1df0#64 ((Survive.unrankCore.drop 24).take 8) :=
    p.lift_at_disjoint (CodeAt.sub hcore 24 8 (by decide)) (by decide) (by decide +kernel)
  have hj32 : CodeAt p.image 0x1e10#64 [0xb61ff0ef#32] :=
    ⟨by decide, by decide, by decide,
      applyRelink_singleton (by decide +kernel) (by decide +kernel) (by omega)⟩
  have hseg3 : CodeAt p.image 0x1e14#64 ((Survive.unrankCore.drop 33).take 5) :=
    p.lift_at_disjoint (CodeAt.sub hcore 33 5 (by decide)) (by decide) (by decide +kernel)
  have hj38 : CodeAt p.image 0x1e28#64 [0xec9ff0ef#32] :=
    ⟨by decide, by decide, by decide,
      applyRelink_singleton (by decide +kernel) (by decide +kernel) (by omega)⟩
  have hseg4 : CodeAt p.image 0x1e2c#64 ((Survive.unrankCore.drop 39).take 4) :=
    p.lift_at_disjoint (CodeAt.sub hcore 39 4 (by decide)) (by decide) (by decide +kernel)
  have hj43 : CodeAt p.image 0x1e3c#64 [0xbb9ff06f#32] :=
    ⟨by decide, by decide, by decide,
      applyRelink_singleton (by decide +kernel) (by decide +kernel) (by omega)⟩
  have hseg5 : CodeAt p.image 0x1e40#64 ((Survive.unrankCore.drop 44).take 7) :=
    p.lift_at_disjoint (CodeAt.sub hcore 44 7 (by decide)) (by decide) (by decide +kernel)
  have hlen : Survive.unrankCore.length = 51 := by decide
  have ha1 := codeAt_append hseg0 (by simpa [hlen] using hj6) (by decide)
  have ha2 := codeAt_append ha1 (by simpa [hlen] using hseg1) (by decide)
  have ha3 := codeAt_append ha2 (by simpa [hlen] using hj23) (by decide)
  have ha4 := codeAt_append ha3 (by simpa [hlen] using hseg2) (by decide)
  have ha5 := codeAt_append ha4 (by simpa [hlen] using hj32) (by decide)
  have ha6 := codeAt_append ha5 (by simpa [hlen] using hseg3) (by decide)
  have ha7 := codeAt_append ha6 (by simpa [hlen] using hj38) (by decide)
  have ha8 := codeAt_append ha7 (by simpa [hlen] using hseg4) (by decide)
  have ha9 := codeAt_append ha8 (by simpa [hlen] using hj43) (by decide)
  have ha10 := codeAt_append ha9 (by simpa [hlen] using hseg5) (by decide)
  have heq : (((((((((Survive.unrankCore.take 6 ++ [0xc11ff06f#32]) ++
      (Survive.unrankCore.drop 7).take 16) ++ [0x01d66c63#32]) ++
      (Survive.unrankCore.drop 24).take 8) ++ [0xb61ff0ef#32]) ++
      (Survive.unrankCore.drop 33).take 5) ++ [0xec9ff0ef#32]) ++
      (Survive.unrankCore.drop 39).take 4) ++ [0xbb9ff06f#32]) ++
      (Survive.unrankCore.drop 44).take 7 = Survive.unrankCoreSg := by decide +kernel
  rwa [heq] at ha10
theorem codeAt_hole2 (h : p.Fits) : CodeAt p.image 0x1f54#64 hole2Code := by
  have h0 := p.base_len_ge h
  have h1 : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams).length ≥ 4000 := by
    rw [put_length (by rw [DpBoot.layerParams_len]; omega)]; exact h0
  have h2 : (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code).length ≥ 4000 := by
    rw [put_length (by change 369 + 10 ≤ _; omega)]; exact h1
  have h3 : (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code).length ≥ 4000 := by
    rw [put_length (by rw [hole1Code_len]; omega)]; exact h2
  have h4 : (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]).length ≥ 4000 := by
    rw [put_length (by change 874 + 1 ≤ _; omega)]; exact h3
  have h5 : (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]).length ≥ 4000 := by
    rw [put_length (by change 911 + 1 ≤ _; omega)]; exact h4
  have hp3 : hole2Code <+: (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]) 981 hole2Code).drop 981 :=
    put_at_idx (by omega)
  have hpRT := put_prefix hp3 (i := 1171) (vs := rtAndH9) (by rw [hole2Code_len]; decide)
  have hpPN := put_prefix hpRT (i := 1257) (vs := BootPack.pnExitCode) (by rw [hole2Code_len]; decide)
  have hp4 := put_prefix hpPN (i := 1320) (vs := hole3Code) (by rw [hole2Code_len]; decide)
  exact ⟨by decide, by decide, by decide, hp4⟩
theorem codeAt_dpRow (h : p.Fits) : CodeAt p.image 0x1f54#64 BootPack.hole2DpExtCode :=
  (Fold91.split_code (p.codeAt_hole2 h)).1
theorem codeAt_copyWords (h : p.Fits) : CodeAt p.image 0x2094#64 BootPack.copyWordsCode := by
  have r := (Fold91.split_code (p.codeAt_hole2 h)).2
  rw [Fold91.next, BootPack.hole2DpExtCode_len] at r; exact r
theorem codeAt_rtAndH9 (h : p.Fits) : CodeAt p.image 0x224c#64 rtAndH9 := by
  have h0 := p.base_len_ge h
  have h1 : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams).length ≥ 4000 := by
    rw [put_length (by rw [DpBoot.layerParams_len]; omega)]; exact h0
  have h2 : (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code).length ≥ 4000 := by
    rw [put_length (by change 369 + 10 ≤ _; omega)]; exact h1
  have h3 : (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code).length ≥ 4000 := by
    rw [put_length (by rw [hole1Code_len]; omega)]; exact h2
  have h4 : (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]).length ≥ 4000 := by
    rw [put_length (by change 874 + 1 ≤ _; omega)]; exact h3
  have h5 : (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]).length ≥ 4000 := by
    rw [put_length (by change 911 + 1 ≤ _; omega)]; exact h4
  have h6 : (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]) 981 hole2Code).length ≥ 4000 := by
    rw [put_length (by rw [hole2Code_len]; omega)]; exact h5
  have hpRT : rtAndH9 <+: (put (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]) 981 hole2Code) 1171 rtAndH9).drop 1171 :=
    put_at_idx (by omega)
  have hpPN := put_prefix hpRT (i := 1257) (vs := BootPack.pnExitCode) (by rw [rtAndH9_len]; decide)
  have hp4 := put_prefix hpPN (i := 1320) (vs := hole3Code) (by rw [rtAndH9_len]; decide)
  exact ⟨by decide, by decide, by decide, hp4⟩
theorem codeAt_rt (h : p.Fits) : CodeAt p.image 0x224c#64 BootPack.rtCode :=
  (Fold91.split_code (p.codeAt_rtAndH9 h)).1
theorem codeAt_packH9 (h : p.Fits) : CodeAt p.image 0x22ac#64 packH9 := by
  have r := (Fold91.split_code (p.codeAt_rtAndH9 h)).2
  rw [Fold91.next, BootPack.rtCode_len] at r
  exact r
theorem codeAt_pnExit (h : p.Fits) : CodeAt p.image 0x23a4#64 BootPack.pnExitCode := by
  have h0 := p.base_len_ge h
  have h1 : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams).length ≥ 4000 := by
    rw [put_length (by rw [DpBoot.layerParams_len]; omega)]; exact h0
  have h2 : (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code).length ≥ 4000 := by
    rw [put_length (by change 369 + 10 ≤ _; omega)]; exact h1
  have h3 : (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code).length ≥ 4000 := by
    rw [put_length (by rw [hole1Code_len]; omega)]; exact h2
  have h4 : (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]).length ≥ 4000 := by
    rw [put_length (by change 874 + 1 ≤ _; omega)]; exact h3
  have h5 : (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]).length ≥ 4000 := by
    rw [put_length (by change 911 + 1 ≤ _; omega)]; exact h4
  have h6 : (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]) 981 hole2Code).length ≥ 4000 := by
    rw [put_length (by rw [hole2Code_len]; omega)]; exact h5
  have h7 : (put (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]) 981 hole2Code) 1171 rtAndH9).length ≥ 4000 := by
    rw [put_length (by rw [rtAndH9_len]; omega)]; exact h6
  have hpPN : BootPack.pnExitCode <+: (put (put (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]) 981 hole2Code) 1171 rtAndH9) 1257 BootPack.pnExitCode).drop 1257 :=
    put_at_idx (by omega)
  have hp4 := put_prefix hpPN (i := 1320) (vs := hole3Code) (by rw [BootPack.pnExitCode_len]; decide)
  exact ⟨by decide, by decide, by decide, hp4⟩
theorem codeAt_hole3 (h : p.Fits) : CodeAt p.image 0x24a0#64 hole3Code := by
  have h0 := p.base_len_ge h
  have h1 : (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams).length ≥ 4000 := by
    rw [put_length (by rw [DpBoot.layerParams_len]; omega)]; exact h0
  have h2 : (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code).length ≥ 4000 := by
    rw [put_length (by change 369 + 10 ≤ _; omega)]; exact h1
  have h3 : (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code).length ≥ 4000 := by
    rw [put_length (by rw [hole1Code_len]; omega)]; exact h2
  have h4 : (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]).length ≥ 4000 := by
    rw [put_length (by change 874 + 1 ≤ _; omega)]; exact h3
  have h5 : (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]).length ≥ 4000 := by
    rw [put_length (by change 911 + 1 ≤ _; omega)]; exact h4
  have h6 : (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]) 981 hole2Code).length ≥ 4000 := by
    rw [put_length (by rw [hole2Code_len]; omega)]; exact h5
  have h7 : (put (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]) 981 hole2Code) 1171 rtAndH9).length ≥ 4000 := by
    rw [put_length (by rw [rtAndH9_len]; omega)]; exact h6
  have h8 : (put (put (put (put (put (put (put (put (BootPack.signBootEntry :: p.runtime.code.drop 1) 268 DpBoot.layerParams) 369 BootPack.signFoldGlue1Code) 622 hole1Code) 874 [0xc11ff06f#32]) 911 [0xbb9ff06f#32]) 981 hole2Code) 1171 rtAndH9) 1257 BootPack.pnExitCode).length ≥ 4000 := by
    rw [put_length (by rw [BootPack.pnExitCode_len]; omega)]; exact h7
  refine ⟨by decide, by decide, ?_, put_at_idx (by change 1320 ≤ _; omega)⟩
  rw [hole3Code_len]; decide
theorem codeAt_sfg2 (h : p.Fits) : CodeAt p.image 0x24a0#64 BootPack.signFoldGlue2Code :=
  (Fold91.split_code (p.codeAt_hole3 h)).1
theorem codeAt_dpChain (h : p.Fits) : CodeAt p.image 0x24b0#64 BootPack.dpChainCode := by
  have r := (Fold91.split_code (p.codeAt_hole3 h)).2
  rw [Fold91.next, show BootPack.signFoldGlue2Code.length = 4 from rfl] at r
  exact (Fold91.split_code r).1
theorem codeAt_lz1B (h : p.Fits) : CodeAt p.image 0x2508#64 BootPack.signLzGlue1PartB := by
  have r := (Fold91.split_code (p.codeAt_hole3 h)).2
  rw [Fold91.next, show BootPack.signFoldGlue2Code.length = 4 from rfl] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show BootPack.dpChainCode.length = 22 from rfl] at r2
  exact (Fold91.split_code r2).1
theorem codeAt_unpack (h : p.Fits) : CodeAt p.image 0x2518#64 Mid.Unpack.code := by
  have r := (Fold91.split_code (p.codeAt_hole3 h)).2
  rw [Fold91.next, show BootPack.signFoldGlue2Code.length = 4 from rfl] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show BootPack.dpChainCode.length = 22 from rfl] at r2
  have r2b := (Fold91.split_code r2).2
  rw [Fold91.next, show BootPack.signLzGlue1PartB.length = 4 from rfl] at r2b
  exact (Fold91.split_code r2b).1
theorem codeAt_clip (h : p.Fits) : CodeAt p.image 0x2570#64 Mid.Clip.code := by
  have r := (Fold91.split_code (p.codeAt_hole3 h)).2
  rw [Fold91.next, show BootPack.signFoldGlue2Code.length = 4 from rfl] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show BootPack.dpChainCode.length = 22 from rfl] at r2
  have r2b := (Fold91.split_code r2).2
  rw [Fold91.next, show BootPack.signLzGlue1PartB.length = 4 from rfl] at r2b
  have r3 := (Fold91.split_code r2b).2
  rw [Fold91.next, show Mid.Unpack.code.length = 22 from Mid.Pack.core_len.2.2] at r3
  exact (Fold91.split_code r3).1
theorem codeAt_packH5 (h : p.Fits) : CodeAt p.image 0x259c#64 packH5 := by
  have r := (Fold91.split_code (p.codeAt_hole3 h)).2
  rw [Fold91.next, show BootPack.signFoldGlue2Code.length = 4 from rfl] at r
  have r2 := (Fold91.split_code r).2
  rw [Fold91.next, show BootPack.dpChainCode.length = 22 from rfl] at r2
  have r2b := (Fold91.split_code r2).2
  rw [Fold91.next, show BootPack.signLzGlue1PartB.length = 4 from rfl] at r2b
  have r3 := (Fold91.split_code r2b).2
  rw [Fold91.next, show Mid.Unpack.code.length = 22 from Mid.Pack.core_len.2.2] at r3
  have r4 := (Fold91.split_code r3).2
  rw [Fold91.next, show Mid.Clip.code.length = 12 from by decide] at r4
  exact r4
theorem unrank_tail_at (h : p.Fits) :
    CodeAt p.image 0x1e5c ShrincsGolfCandidate.S2769.Machine.hlpEmitVar := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq,convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap; omega
  have hm : (fallbackMid p.scan p.batch).length = 206 :=
    fallback_length p.scan p.batch (by rw [h.space])
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0b80106f
    (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
      Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail))))))))
  have hb' : Sr.UO.offerPre.length + 330 + post.length < 2 ^ 32 := by
    rw [← wots_length Sr.UO.offerPre (fallbackMid p.scan p.batch) post hm]; exact hb
  have ht := wots_tail (pre := Sr.UO.offerPre) (mid := fallbackMid p.scan p.batch)
    (post := post) (extra := p.extra ++ Lower.books) hm hb'
  have haddr : wotsBase Sr.UO.offerPre + 0x420#64 + BitVec.ofNat 64 (4 * 51) = 0x1e5c#64 := by decide
  rw [haddr] at ht
  have hcode : CodeAt p.runtime 0x1e5c ShrincsGolfCandidate.S2769.Machine.hlpEmitVar := by
    rw [p.image_eq]; exact ht
  exact p.lift_at hcode (by decide)
theorem unrank_pad_at (h : p.Fits) :
    CodeAt p.image 0x1e88 [0x03079793#32, 0x0307d793#32, 0x000a0513#32, 0x7b40006f#32] := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq,convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap; omega
  have hm : (fallbackMid p.scan p.batch).length = 206 :=
    fallback_length p.scan p.batch (by rw [h.space])
  let post := Sr.UO.signPost (Sr.UO.Retry.exits bootJump 0x51c0006f) (Sr.UO.Retry.body p.fail 0x0b80106f
    (Sr.UO.Guard.block (Left.driver 0x07c0006f 0x0880006f (Left.markCode (Twins.code ++
      Twins.start p.win (lowerFolds (savedFolds (Lower.bodyCode p.tail))))))))
  have hb' : Sr.UO.offerPre.length + 330 + post.length < 2 ^ 32 := by
    rw [← wots_length Sr.UO.offerPre (fallbackMid p.scan p.batch) post hm]; exact hb
  have ht := wots_pad (pre := Sr.UO.offerPre) (mid := fallbackMid p.scan p.batch)
    (post := post) (extra := p.extra ++ Lower.books) hm hb'
  have haddr : wotsBase Sr.UO.offerPre + 0x420#64 + BitVec.ofNat 64 (4 * 62) = 0x1e88#64 := by decide
  rw [haddr] at ht
  have hcode : CodeAt p.runtime 0x1e88 [0x03079793#32, 0x0307d793#32, 0x000a0513#32, 0x7b40006f#32] := by
    rw [p.image_eq]; exact ht
  exact p.lift_at hcode (by decide)
theorem old_front (h : p.Fits) : CodeAt p.runtime mainEntry Sr.UO.offerPre := by
  have hb : p.body.length < 2 ^ 32 := by
    have cap := (p.runtime_valid h).1
    rw [p.image_eq,convert_byteSize] at cap
    unfold MAX_PROGRAM_BYTES at cap; omega
  have body : CodeAt p.runtime mainEntry p.body :=
    main_code p.body (p.extra ++ Lower.books) hb
  have full := CodeAt.sub body 0 Sr.UO.offerPre.length (by simp [Parts.body,wotsBody])
  rw [List.drop_zero,Parts.body,wotsBody,List.take_left] at full
  exact full
theorem lift_retry (h : p.Fits) (u : Sr.UO.Retry.Linked p.runtime True) :
    Sr.UO.Retry.Linked p.image := by
  have o := u.offers.1
  have w := o.unrank
  refine ⟨⟨⟨p.lift_at o.init (by decide),p.lift_at o.offer (by decide),
    p.lift_at o.word (by decide),
    ⟨p.codeAt_clip h, p.codeAt_unrankCoreSg h, p.codeAt_sgHead h, p.codeAt_sgTail h, p.codeAt_sgEntry h⟩,
    ⟨p.lift_at w.divmod_128_64 (by decide),p.lift_at w.unrank_half (by decide)⟩⟩,
    p.lift_at u.offers.2 (by decide)⟩,p.lift_at u.entry (by decide),
    p.lift_at u.chains (by decide),p.lift_at u.d0 (by decide),p.lift_at u.d8 (by decide),p.lift_at u.mid (by decide),
    p.lift_at u.start (by decide),p.lift_at u.stop (by decide),p.lift_at u.hit (by decide),
    p.lift_at u.again (by decide),p.lift_at u.won (by decide),p.lift_at u.lost (by decide),?_⟩
  have hit : CodeAt p.image Sr.UO.hitPC [0x5600006f#32] :=
    p.lift_at (CodeAt.sub (p.old_front h) 84 1 (by decide)) (by decide)
  have fail : CodeAt p.image Sr.UO.failPC [0x5600006f#32] :=
    p.lift_at (CodeAt.sub (p.old_front h) 85 1 (by decide)) (by decide)
  intro s
  exact ⟨fun atHit => Sr.UO.Retry.jump hit 0x560 rfl atHit,
    fun atFail => Sr.UO.Retry.jump fail 0x560 rfl atFail⟩
theorem uOneHole_at (h : p.Fits) : CodeAt p.image 0x1958 Sr.UO.uOneHole :=
  p.lift_at (CodeAt.sub (p.old_front h) 86 6 (by decide)) (by decide)
theorem lift_lower (h : p.Fits) (u : Lower.At p.runtime 0x3500 True) : Lower.At p.image 0x3500 := by
  have f := u.folds
  have q := u.search
  refine ⟨⟨⟨fun l => p.lift_at (f.fold l) ?_,fun l => p.lift_at (f.ret l) ?_,
    p.lift_at f.bank (by decide),p.lift_at f.hole (by decide)⟩,p.lift_at f.flush (by decide),p.lift_at f.done (by decide)⟩,
    ⟨⟨p.lift_at q.enter (by decide),p.lift_at q.body (by decide),p.lift_hi q.sort (by decide)⟩,
      p.lift_retry h q.retry,p.lift_at q.stub (by decide),p.lift_at q.tr (by decide),p.lift_at q.tr2 (by decide)⟩,
    p.lift_at u.init (by decide),p.lift_at u.call (by decide),p.lift_at u.cache (by decide),
    p.lift_at u.args (by decide),p.lift_at u.top (by decide),p.lift_at u.walk (by decide),
    p.lift_at u.hop (by decide),p.lift_at u.miss (by decide)⟩
  all_goals fin_cases l <;> decide
theorem lift_transform (l : Fin 4) (u : Placed p.runtime l) : Placed p.image l := by
  refine ⟨p.lift_at u.core (by decide),p.lift_at u.prf (by decide),p.lift_at u.ret (by decide),
    p.lift_at u.fixed (by decide),p.lift_at u.sharedDigit (by decide),
    p.lift_at u.back (by decide),p.lift_at u.start (by decide),p.lift_at u.call (by decide),
    p.lift_at u.reset (by decide),p.lift_at u.arg (by decide),p.lift_at u.scatCall (by decide),
    p.lift_at u.scatH (by decide),p.lift_at u.move (by decide),p.lift_at u.next (by decide),
    p.lift_at u.done (by decide)⟩
theorem params_at (h : p.Fits) (l : Fin 4) : CodeAt p.image (pc l) (params l) := by
  have hp : CodeAt p.image 0x1430 DpBoot.layerParams := p.codeAt_layerParams h
  fin_cases l
  · exact CodeAt.sub hp 0 4 (by decide)
  · exact CodeAt.sub hp 4 4 (by decide)
  · exact CodeAt.sub hp 8 4 (by decide)
  · exact CodeAt.sub hp 12 4 (by decide)
theorem link (h : p.Fits) : p.LinkAt p.image := by
  have u := p.runtime_link h
  refine ⟨p.lift_lower h u.lower,p.lift_hi u.route (by decide),p.lift_hi u.picker (by decide),
    p.lift_at u.children (by decide),fun l => p.lift_transform l (u.transform l),
    fun l => p.lift_hi (u.lowerExit l) ?_,p.lift_at u.topExit (by decide),
    p.lift_hi u.extraCode (by decide),p.lift_hi u.moved (by decide),p.lift_at u.entry (by decide),p.lift_at u.beginAt (by decide),
    p.lift_hi u.rest (by decide)⟩
  fin_cases l <;> decide
theorem rootDisp_at (h : p.Fits) : CodeAt p.image 0x385c Sr.TopE.Select.rootDisp := by
  have sub := CodeAt.sub (p.link h).moved 22 2 (by have := h.sites.size; omega)
  rw [h.sites.disp] at sub; exact sub
theorem visitLoad_at (h : p.Fits) : CodeAt p.image 0x3864 Sr.TopE.Select.visitLoad := by
  have sub := CodeAt.sub (p.link h).moved 24 2 h.sites.size
  rw [h.sites.load] at sub; exact sub
theorem sel_at (h : p.Fits) : Sr.UO.Retry.Twins.Sel p.image := by
  obtain ⟨link,ret,fail,_⟩ := Sr.TopE.Select.linkW (base := 0x3428) (p.rootDisp_at h) (p.visitLoad_at h) (p.link h).picker
  have hinit := CodeAt.sub (p.link h).moved 19 3 (by have := h.sites.size; omega)
  rw [h.sites.last] at hinit
  exact ⟨hinit,link,ret,fail⟩
theorem sharedInit_at (h : p.Fits) : Lower.SharedInit p.image :=
  ⟨(p.link h).lower.call,(p.link h).lower.rest,(p.sel_at h).initSite⟩
theorem cash_at (h : p.Fits) : CodeAt p.image 0x2aec Survive.Link.cashWords :=
  (p.link h).lower.folds.hole
theorem disp_at (h : p.Fits) : CodeAt p.image 0x2628 Sr.Packed.dispCode2 := by
  have r := CodeAt.sub ((p.link h).lower.search.body) 24 3 (by decide)
  rw [show (Sr.UO.Retry.Twins.code.drop 24).take 3 = Sr.Packed.dispCode2 by decide] at r
  exact r
theorem finish_at (h : p.Fits) : CodeAt p.image 0x25e0 ShrincsGolfCandidate.CodeW.Dig.M.Linked.finishCode := by
  have r := CodeAt.sub ((p.link h).lower.search.body) 6 7 (by decide)
  rw [show (Sr.UO.Retry.Twins.code.drop 6).take 7 = ShrincsGolfCandidate.CodeW.Dig.M.Linked.finishCode by decide] at r
  exact r
theorem sRanksNew_at (h : p.Fits) : CodeAt p.image 0x25fc (ShrincsGolfCandidate.CodeW.Dig.M.ranksCode.take 7 ++ [0xefdff06f#32]) := by
  have r := CodeAt.sub ((p.link h).lower.search.body) 13 8 (by decide)
  rw [show (Sr.UO.Retry.Twins.code.drop 13).take 8 = ShrincsGolfCandidate.CodeW.Dig.M.ranksCode.take 7 ++ [0xefdff06f#32] by decide] at r
  exact r
theorem leftBody_at (h : p.Fits) : CodeAt p.image 0x3f10 Sr.TopE.Select.leftBodyP5 := by
  have r := CodeAt.sub (p.link h).rest 398 22 (by have := h.words; omega)
  rw [h.r5] at r; exact r
theorem indexSub_at (h : p.Fits) : CodeAt p.image 0x3f30 Sr.Packed.indexSubCode :=
  CodeAt.sub (p.leftBody_at h) 8 14 (by decide)
theorem twinsUnpack_at (h : p.Fits) : CodeAt p.image 0x362c Sr.TopE.Select.twinsUnpack :=
  (p.sel_at h).link.unpack
theorem pubSub_at (h : p.Fits) : CodeAt p.image 0x3670 Sr.Packed.pubSubCode := by
  obtain ⟨pre,_⟩ := Fold91.split_code (p.link h).picker
  exact CodeAt.sub pre 176 19 (by change _ ≤ 198; decide)
theorem ownerW_at (h : p.Fits) : CodeAt p.image 0x3340 Sr.C18.ownerHoleW :=
  Sr.C18.code_at_eq (CodeAt.sub (p.link h).lower.walk 114 28 (by decide)) (by decide)
theorem ownerC_at (h : p.Fits) : CodeAt p.image 0x39e4 Sr.TopE.Select.Fallback.C18.ownerHoleC := by
  have r := CodeAt.sub (p.link h).rest 66 29 (by have := h.words; omega)
  rw [h.r6] at r; exact r
theorem ownerS1_at (h : p.Fits) : CodeAt p.image 0x3448 Sr.TopE.Select.ownerHoleS1 :=
  CodeAt.sub (p.sel_at h).link.code 36 15 (by decide)
theorem ownerS2_at (h : p.Fits) : CodeAt p.image 0x36bc Sr.TopE.Select.ownerHoleS2 := by
  obtain ⟨pre,_⟩ := Fold91.split_code (p.link h).picker
  exact CodeAt.sub pre 195 3 (by change _ ≤ 198; decide)
theorem put_at (h : p.Fits) : Sr.Packed.PutG p.image 0x32ec 0x3324 7 :=
  Sr.C18.put_sg (p.link h).lower.walk (CodeAt.sub (p.cash_at h) 180 24 (by decide)) (p.link h).lower.search.stub (p.indexSub_at h) (p.pubSub_at h)
theorem tr_at (h : p.Fits) : CodeAt p.image 0x2694 Sr.C18.sgTr :=
  (p.link h).lower.search.tr
theorem hop_at (h : p.Fits) : CodeAt p.image 0x33ac Sr.Packed.hopCode2 :=
  (p.link h).lower.hop
theorem init_at (h : p.Fits) : CodeAt p.image
    ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.SharedInit.initPC ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.SharedInit.whole := by
  have r := CodeAt.sub (p.link h).rest 1313 20 (by have := h.words; omega)
  rw [h.r4] at r; exact r
theorem sgS_at (h : p.Fits) : CodeAt p.image 0x3d8c (Sr.Packed.sgS ++ [0xfe000893#32,0x9d1fe0ef#32,0x2e00106f#32]) := by
  have r := CodeAt.sub (p.link h).rest 301 31 (by have := h.words; omega)
  rw [h.r7] at r; exact r
theorem dispatch_at (h : p.Fits) : CodeAt p.image 0x3b1c Sr.TopE.Select.buildDispatch := by
  have r := CodeAt.sub (p.link h).rest 144 5 (by have := h.words; omega)
  rw [h.rOut] at r; exact r
theorem wb_at (h : p.Fits) : CodeAt p.image 0x2790 ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.signWb :=
  CodeAt.sub (p.link h).lower.folds.bank 56 85 (by decide)
theorem ownerA1_at (h : p.Fits) : CodeAt p.image 0x276c ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerHoleA1 :=
  CodeAt.sub (p.link h).lower.folds.bank 47 9 (by decide)
theorem ownerA2_at (h : p.Fits) : CodeAt p.image 0x2904 ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact.ownerHoleA2 :=
  CodeAt.sub (p.link h).lower.folds.bank 149 46 (by decide)
theorem lift_guard (u : Sr.UO.Guard.PreBlocks p.runtime) : Sr.UO.Guard.PreBlocks p.image :=
  ⟨p.lift_at u.loop (by decide), p.lift_at u.merge (by decide), p.lift_at u.setup (by decide)⟩
theorem layout (h : p.Fits) : Keygen.Table (dataBase p.runtime) ∧
    dataBase p.runtime + p.runtime.data.length = MEMORY_BYTES := by
  rw [p.image_eq]
  exact data_layout _ _ (p.data_fit h).1 (p.data_fit h).2
theorem data_at (h : p.Fits) (d : DataAt p.runtime.data (dataBase p.runtime) s) :
    DataAt Ntt.data (dataBase p.runtime) s ∧ Survive.RodataAt s ∧
    ∀ l, DataAt (Setup.book l) (Lower.addr l) s :=
  ⟨ntt_data p.body (p.extra ++ Lower.books) d, loaded_ro (p.extra ++ Lower.books) p.body (p.data_fit h).1 (p.data_fit h).2 d,
    Lower.loaded (extra := p.extra) h.small h.align (body := p.body) d⟩
theorem extra_at (h : p.Fits) (d : DataAt p.runtime.data (dataBase p.runtime) s) :
    DataAt p.extra 0xfe9cc0 s := by
  rw [p.base_addr h] at d
  change DataAt (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) 0xfd7940 s at d
  rw [List.append_assoc,List.append_assoc p.extra] at d
  have h0 := (DpBoot.split_data (b := 0xfe9cc0) d
    (by rw [List.length_append,Ntt.data_length,List.length_replicate])
    (by rw [List.length_append,Ntt.data_length,List.length_replicate])).2
  rw [List.append_assoc] at h0
  exact (DpBoot.split_data (b := 0xff2970) h0 (by rw [h.stored]) (by rw [h.stored])).1
theorem table_at (h : p.Fits) (d : DataAt p.runtime.data (dataBase p.runtime) s) :
    DataAt Mid.dataBytes Mid.bookBase s ∧ DataAt WDp.Dual.tables WDp.Dual.metaBase s ∧
    Mid.Gate.ConstAt s ∧ Mid.Clip.Loaded s := by
  have a := p.extra_at h d
  rw [h.concrete] at a
  exact Mid.Pack.data_slices a
open ShrincsGolfCandidate.S2795.Machine.RodInit (dataSt load_ne load_word load_bytes seed_lo seed_hi len_bytes)
theorem read_initial (above : 0x100000 ≤ dataBase im)
    (sz : dataBase im+im.data.length ≤ MEMORY_BYTES) (sub : Submission) (sk : SecretKey) (msg : Message)
    (lay : sub.layout = layout69) (code : sub.image .sign = im) :
    let s := initialState sub .sign (sk,msg)
    s.pc = 0x1000 ∧ s.getReg .x2 = w (dataBase im) ∧
      DataAt im.data (dataBase im) s ∧
      s.getMem 16 = (S2795.skSeedOf sk).extractLsb' 0 64 ∧
      s.getMem 24 = (S2795.skSeedOf sk).extractLsb' 64 64 ∧
      (∀ i < 4, s.getMem (w (8*i)) = sk.extractLsb' (64*i) 64) ∧
      (∀ i < 4, s.getMem (w (48+8*i)) = msg.extractLsb' (64*i) 64) := by
  let base := dataBase im
  let a := dataSt base im.data
  let b := a.writeBytesAsWords (w 0) (bytes sk)
  let c := b.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk,msg) = c.setReg .x2 (w base) := by
    simp only [initialState,code,inputBuffers,lay,List.foldl_cons,List.foldl_nil]
    rfl
  have bound : base+im.data.length ≤ 2^24 := sz
  change 0x100000 ≤ base at above
  have keep (q : Word) (hq : q.toNat < 48 ∨ 80 ≤ q.toNat) : c.getMem q = b.getMem q :=
    load_ne b 48 32 _ q (len_bytes msg) (by decide) hq
  dsimp only
  rw [init]
  refine ⟨?_,MachineState.getReg_setReg_eq (by decide),?_,
    (keep 16 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 2 (by decide)).trans (seed_lo sk)),
    (keep 24 (by decide)).trans ((load_bytes a 0 sk rfl (by decide) 3 (by decide)).trans (seed_hi sk)),?_,?_⟩
  · simp only [c,b,a,dataSt,MachineState.pc_setReg,MachineState.pc_writeBytesAsWords]; rfl
  · intro j hj
    have hi : 80 ≤ (w (base+8*j)).toNat := by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega
    exact (keep _ (.inr hi)).trans ((load_ne a 0 32 _ _ (len_bytes sk) (by decide)
      (Or.inr (by omega))).trans (load_word im.data j base initialMachine (by omega) hj))
  · intro i hi
    have k := keep (w (8*i)) (by rw [w,bv_ofNat_toNat_of_lt (by omega)]; omega)
    exact k.trans (by
      simpa only [Nat.zero_add] using load_bytes a 0 sk rfl (by decide) i (by omega))
  · intro i hi
    exact load_bytes b 48 msg rfl (by decide) i (by omega)
theorem read_initial_zero (_above : 0x100000 ≤ dataBase im)
    (sz : dataBase im + im.data.length ≤ MEMORY_BYTES) (sub : Submission) (sk : SecretKey)
    (msg : Message) (lay : sub.layout = layout69) (code : sub.image .sign = im)
    {a : Word} (hlo : 80 ≤ a.toNat) (hhi : a.toNat < dataBase im ∨ dataBase im + im.data.length ≤ a.toNat) :
    (initialState sub .sign (sk, msg)).getMem a = 0#64 := by
  let base := dataBase im
  let x := dataSt base im.data
  let y := x.writeBytesAsWords (w 0) (bytes sk)
  let z := y.writeBytesAsWords (w 48) (bytes msg)
  have init : initialState sub .sign (sk, msg) = z.setReg .x2 (w base) := by
    simp only [initialState, code, inputBuffers, lay, List.foldl_cons, List.foldl_nil]; rfl
  have bound : base + im.data.length ≤ 2 ^ 24 := sz
  rw [init, MachineState.getMem_setReg]
  rw [load_ne y 48 32 _ a (len_bytes msg) (by decide) (.inr hlo)]
  rw [load_ne x 0 32 _ a (len_bytes sk) (by decide) (.inr (by omega))]
  rw [load_ne initialMachine base im.data.length im.data a rfl (by omega) hhi]
  rfl
shrincs_block bootBlock := symRun {} boot 0x38cc#64 4
theorem boot_tail (h : p.Fits) (hp : s.pc = 0x13dc) :
    ∃ t, Steps p.image s 8 8 t ∧ t.pc = pc 3 ∧ t.getReg .x3 = s.getReg .x2 ∧
      t.getReg .x2 = 0xfa0000 ∧ t.getReg .x18 = 0 ∧ ∀ q, t.getMem q = s.getMem q := by
  have h1 : CodeAt p.runtime 0x13dc#64 [0x0640006f#32] :=
    ⟨by decide,by decide,by decide,⟨TreeField.prfCode ++ (0x00008067#32 :: conversions p.body),rfl⟩⟩
  have h2 : CodeAt p.runtime bodyEntry [0x3e40006f#32] :=
    ⟨by decide,by decide,by decide,⟨(conversions p.body).tail,rfl⟩⟩
  have a := Sr.UO.Retry.jump (p.lift_at h1 (by decide)) 100 rfl hp
  have b := Sr.UO.Retry.jump (s:=s.setPC bodyEntry) (p.lift_at h2 (by decide)) 996 rfl rfl
  have first : Steps p.image s 2 2 (s.setPC mainEntry) := a.trans b
  have go : CodeAt p.image mainEntry [0x6ac0006f#32] :=
    p.lift_at (CodeAt.sub (p.old_front h) 0 1 (by decide)) (by decide)
  have link := p.link h
  have next := Sr.UO.Retry.jump (s := s.setPC mainEntry) go 0x6ac rfl rfl
  have last := Sr.UO.Retry.jump (s := s.setPC Sr.UO.startPC) link.entry 0x1a84 rfl rfl
  have run := symRun_sound bootBlock link.beginAt (s.setPC 0x38cc) rfl trivial
  exact ⟨_,((first.trans next).trans last).trans run,rfl,rfl,rfl,rfl,fun _ => rfl⟩
abbrev preSteps : Nat := 13582008
abbrev preCycles : Nat := 13625011
abbrev generated : Nat × Nat := (0xfd6000,0x1000000)
def Inputs (s : MachineState) (sk : SecretKey) (msg : Message) : Prop :=
  DataAt p.runtime.data (dataBase p.runtime) s ∧
  (∀ i < 4, s.getMem (w (8*i)) = sk.extractLsb' (64*i) 64) ∧
  (∀ i < 4, s.getMem (w (48+8*i)) = msg.extractLsb' (64*i) 64) ∧
  RouteTabAt s
theorem inputs_keep (h : p.Fits) {sk : SecretKey} {msg : Message} (a : p.Inputs s sk msg)
    (fr : MemEqOutside (SFit.treeFrame 3 false ++ Lower.searchFrame) s t) :
    p.Inputs t sk msg := by
  have bound : dataBase p.runtime+p.runtime.data.length = 2^24 := (p.layout h).2
  have base : 0xfa2660 ≤ dataBase p.runtime := by
    rw [p.image_eq]
    exact (Link.linked (conversions p.body) _ (p.data_fit h).1 (p.data_fit h).2).2.2.1
  refine ⟨fun i hi => (fr _ ?_).trans (a.1 i hi),fun i hi => (fr _ ?_).trans (a.2.1 i hi),
    fun i hi => (fr _ ?_).trans (a.2.2.1 i hi),
    a.2.2.2.frame fr (by simp [SFit.treeFrame,Lower.searchFrame,show SFit.cacheEnd = 0x6fe5d0 from rfl])⟩
  all_goals
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [SFit.treeFrame,Lower.searchFrame,show SFit.cacheEnd = 0x6fe5d0 from rfl]; omega
variable {sub : Submission} {sk : SecretKey} {msg : Message}
def leafBudget (l : Fin 4) (lf : Nat) (cached : Bool) :=
  (Fold91.Trace.Compact.price l (Fold91.Trace.first l lf) (Fold91.row91 l).size).cycles + 1 + 600 +
    if cached then 0 else
      (htN l - 1) * ((Fold91.total l (Fold91.row91 l).size).cycles + 1 + 256)
theorem lower_room (hl : l.val < 3) (lf : Nat) (cached : Bool) :
    cycles l + leafBudget l lf cached ≤ (if cached then SFit.hit l else SFit.fresh l) := by
  rw [prices,leafBudget,Fold91.Trace.active_charge l hl,Fold91.leaf_charge]
  fin_cases l <;> first | contradiction | cases cached <;> decide
/-- On either retry path recover the seed from the preserved input.
Stop on the layer's exit word, before launching any leaf. -/
theorem lower_run (h : p.Fits) (hl : l.val < 3) (inp : p.Inputs s sk msg)
    (hp : s.pc = pc l ∧ s.getReg .x2 = 0xfa0000) (base : s.getReg .x3 = w (dataBase p.runtime))
    (tree : Fin (2^64)) (tr : s.getReg .x18 = w tree) :
    SimRun p.image s (PairedVerify.NewRow.coefsM (S2795.skSeedOf sk) l tree) (steps l) fun t cs c =>
      t.pc = pc l 56 ∧ t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside frame s t ∧
      p.Inputs t sk msg ∧ Matrix l cs t ∧ c.cycles = cycles l ∧
      c.blocks = TreeField.prfCalls l ∧ c.calls = TreeField.prfCalls l ∧
      ∀ lf cached, c.cycles + leafBudget l lf cached ≤
        (if cached then SFit.hit l else SFit.fresh l) := by
  have run := starts_run ((p.link h).transform l) (p.params_at h l) hp.2 (p.layout h).1 (p.data_at h inp.1).1 hp.1
    base tree tr (S2795.skSeedOf sk) ((inp.2.1 2 (by decide)).trans (seed_lo sk))
      ((inp.2.1 3 (by decide)).trans (seed_hi sk))
  refine run.conseq le_rfl ?_
  rintro t cs c ⟨pos,stack,fr,cells,cyc,blocks,calls⟩ _
  refine ⟨pos,stack,fr,p.inputs_keep h inp ?_,cells,cyc,blocks,calls,?_⟩
  · intro q hq
    apply fr
    simp [SFit.treeFrame,Lower.searchFrame,frame] at hq ⊢
    omega
  · rw [cyc]
    exact lower_room hl
theorem convert_driver_at : CodeAt p.image 0x15ec (NttBoot.driver 0xcf1ff06f#32) := by
  refine p.lift_at ?_ (by decide)
  rw [p.image_eq]
  exact Link.convert_driver p.body (p.extra ++ Lower.books)
theorem convert_fold_at : CodeAt p.image 0x1554 FoldGen.tabCode := by
  refine p.lift_at ?_ (by decide)
  rw [p.image_eq]
  exact Link.convert_fold p.body (p.extra ++ Lower.books)
private theorem pre_match :
    Lz.bytesMatch ((Lower.books ++ fTables) ++ offerBytes) BootPack.signPreNat 0 = true := by
  decide +kernel
private theorem rtw_routeTab :
    ∀ i < 154, BootPack.rtw i = BitVec.ofNat 64 (routeTab.getD i 0) := by
  decide +kernel
theorem scatter_initial (h : p.Fits) (embeddedAt : CodeAt p.image 0x4dd8#64 DpBoot.embedded)
    (rbExtAt : BootPack.RbCodeAt p.image)
    (exitAt : CodeAt p.image 0x4bf4#64 BootPack.signExitCode)
    (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    ∃ a m y, Steps p.image s m y a ∧ m ≤ preSteps ∧ y ≤ preCycles ∧
      a.getReg .x2 = 0xfa0000 ∧ p.Inputs a sk msg ∧
      MemEqOutside [generated] s a ∧ Lower.Scatter p.image a (S2795.skSeedOf sk) (steps 3+1) := by
  have habove : 0x100000 ≤ dataBase p.image := by rw [p.image_base h]; decide
  have hsz : dataBase p.image + p.image.data.length ≤ MEMORY_BYTES := by
    rw [p.image_base h, (p.image_lengths h).2]; decide
  obtain ⟨hp, hsp, d, lo, hi, key, message⟩ :=
    read_initial habove hsz sub sk msg lay code
  let s := initialState sub .sign (sk, msg)
  have hsp' : s.getReg .x2 = BitVec.ofNat 64 BootPack.signDiskBase := by
    rw [p.image_base h] at hsp; exact hsp
  have hd : DataAt BootPack.signDisk BootPack.signDiskBase s := by
    rw [p.image_base h] at d; exact d
  have hzero : ∀ a : Word, 0xfd6000 ≤ a.toNat → (a.toNat < BootPack.signDiskBase ∨ BootPack.signDiskBase + 1320 ≤ a.toNat) → s.getMem a = 0#64 :=
    fun a hlo hhi => read_initial_zero habove hsz sub sk msg lay code (by omega)
      (by rw [p.image_base h, (p.image_lengths h).2]; exact hhi)
  have hpre_len : ((Lower.books ++ fTables) ++ offerBytes).length = 4896 := by
    simp only [List.length_append, Lower.books_length, fTables_length, show offerBytes.length = 32 from rfl]
  have hs2 : CodeAt p.image 0x4dd8#64 BootPack.s2SlotCode := (Fold91.split_code embeddedAt).1
  have hlz : CodeAt p.image 0x5014#64 (Lz.SgC.lzLoopCode ++ LzSg.retCode) := by
    have r := (Fold91.split_code embeddedAt).2
    rw [Fold91.next, DpBoot.s2Slot_length] at r; exact r
  obtain ⟨u1, m1, y1, hm1, hy1, hr1, hu1_pc, hu1_sp, hu1_pad, hu1_suf, hu1_rt, hu1_m⟩ :=
    BootPack.signBoot_core (p.codeAt_entry h) p.convert_fold_at (p.convert_foldGlue1_at h) hs2 hlz
      (p.codeAt_dpRow h) (p.codeAt_copyWords h) (p.codeAt_dpChain h) (p.codeAt_lz1B h) (p.codeAt_buildAllDp h) (p.codeAt_sfg2 h)
      (p.codeAt_rt h) (p.codeAt_pnExit h) exitAt rbExtAt (CodeAt.sub (p.link h).lower.ranksTail 0 9 (by decide)) hpre_len pre_match hp hsp' hd hzero
  have hsuf_eq : (PairedDisk.pool ++ ((Lower.books ++ fTables) ++ offerBytes)) ++ verifyData = p.suffix := by
    rw [Survive.pool_shared, ← h.concrete]
    simp only [Parts.suffix, List.append_assoc]
  rw [hsuf_eq] at hu1_suf
  obtain ⟨u2, m2, y2, hr2, hm2, hy2, hu2_pc, hu2_sp, hu2_data, hu2_m⟩ :=
    NttBoot.install p.convert_driver_at
      ⟨BitVec.ofNat 21 (2 ^ 21 - 784), rfl, by decide⟩
      (a := 0xfd7940) (suffix := p.suffix) hu1_pc hu1_sp (by decide)
      (by rw [(p.lengths h).2.2]; decide) hu1_pad hu1_suf
  obtain ⟨a, ua, ap, ar, stack, x18, am⟩ := p.boot_tail h hu2_pc
  have hgen : MemEqOutside [generated] s a := by
    intro q hq
    simp only [generated, List.forall_mem_singleton] at hq
    exact (am q).trans ((hu2_m q (by simp; omega)).trans (hu1_m q (by simp; omega)))
  have hmem_low : ∀ q : Word, q.toNat < 80 → a.getMem q = s.getMem q := fun q hq =>
    hgen q (by simp [generated]; omega)
  have hrdata : p.runtime.data = (Ntt.data ++ List.replicate 8 0) ++ p.suffix := by
    change (((Ntt.data ++ List.replicate 8 0) ++ ((p.extra ++ Lower.books) ++ fTables))
      ++ (offerBytes ++ verifyData)) = _
    rw [List.append_assoc]; rfl
  have data : DataAt p.runtime.data (dataBase p.runtime) a := by
    rw [p.base_addr h, hrdata]
    exact fun i hi => (am _).trans (hu2_data i hi)
  obtain ⟨ntt, ro, book⟩ := p.data_at h data
  have link := p.link h
  have addr : a.getReg .x3 = w (dataBase p.runtime) := by
    rw [ar, hu2_sp, p.base_addr h]
  have ha_rt : RouteTabAt a := fun i hi => by
    have hqa : (BitVec.ofNat 64 (0xfd6000 + 8 * i)).toNat = 0xfd6000 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [am, hu2_m _ (by simp [hqa]; omega), hu1_rt i hi, rtw_routeTab i hi]
  have input : p.Inputs a sk msg :=
    ⟨data,
     fun i ii => (hmem_low _ (by rw [w, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (key i ii),
     fun i ii => (hmem_low _ (by rw [w, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (message i ii),
     ha_rt⟩
  exact ⟨a, m1 + m2 + 8, y1 + y2 + 8, (hr1.trans hr2).trans ua,
    by unfold preSteps; omega, by unfold preCycles; omega, stack, input, hgen,
    top_scatter (link.transform 3) (p.params_at h 3) stack link.topExit (p.layout h).1 ntt ro
      (book 3) ap addr x18 _
      ((hmem_low 16 (by decide)).trans lo) ((hmem_low 24 (by decide)).trans hi)⟩
private theorem keep_frame {frames : List (Nat × Nat)} {a : MachineState}
    (first : MemEqOutside [generated] s a) (last : MemEqOutside frames a t) :
    MemEqOutside (generated :: frames) s t := by
  intro q hq
  apply (last q (fun r hr => hq r (List.mem_cons_of_mem _ hr))).trans
  apply first
  intro r hr
  rcases List.mem_singleton.mp hr with rfl
  exact hq _ (List.mem_cons_self ..)
def cacheSteps := preSteps + (steps 3+1+(12585569+3))
theorem initial_leaves (h : p.Fits) (embeddedAt : CodeAt p.image 0x4dd8 DpBoot.embedded) (rbExtAt : BootPack.RbCodeAt p.image) (exitAt : CodeAt p.image 0x4bf4#64 BootPack.signExitCode) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.leavesM (S2795.skSeedOf sk)) cacheSteps fun t ys k =>
      t.pc = 0x30cc ∧ t.getReg .x2 = 0xfa0000 ∧ t.getReg .x3 = w (Lower.addr 3) ∧
      t.getReg .x12 = 0 ∧ DataAt (Setup.book 3) (Lower.addr 3) t ∧
      StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧ Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      MemEqOutside (generated :: SFit.treeFrame 3 false) s t ∧ k.blocks ≤ 380854 ∧ k.cycles ≤ preCycles+SFit.fresh 3 := by
  obtain ⟨a,m,y,sa,hm,hy,stack,_,mem,pre⟩ := p.scatter_initial h embeddedAt rbExtAt exitAt lay code sk msg
  refine (SimRun.steps_then sa (Lower.leaves_run (p.link h).lower (p.init_at h) pre)).conseq (Nat.add_le_add_right hm _) ?_
  rintro t ys k ⟨c,⟨pos,reg,tree,book,staged,save,⟨sp,cap,fr⟩,blocks⟩,_,rfl⟩ _
  exact ⟨pos,sp.trans stack,reg,tree,book,staged,save,keep_frame mem fr,
    by simpa only [ExecCost.add,Nat.zero_add] using blocks,Nat.add_le_add hy cap⟩
open ShrincsGolfCandidate.S2795.Machine.Specs
theorem driver_of_children (h : p.Fits) (hsp : 0xfa0000 ≤ sp.toNat)
    (children : Sr.TopE.Select.Children p.image 0x3428 sp) : Lower.Driver p.image sp :=
  Sr.TopE.Select.signer (p.rootDisp_at h) (p.visitLoad_at h) (p.link h).picker (p.leftBody_at h) (p.dispatch_at h) (CodeAt.sub (p.link h).lower.search.body 0 3 (by decide))
    (CodeAt.sub (p.link h).lower.search.body 3 3 (by decide)) hsp children
theorem sparseTree_spec (h : p.Fits) (embeddedAt : CodeAt p.image 0x4dd8 DpBoot.embedded) (rbExtAt : BootPack.RbCodeAt p.image) (exitAt : CodeAt p.image 0x4bf4#64 BootPack.signExitCode) (lay : sub.layout = layout69) (code : sub.image .sign = p.image)
    (children : Sr.TopE.Select.Children p.image 0x3428 0xfa0000) (sk : SecretKey) (msg : Message) :
    let s := initialState sub .sign (sk,msg)
    SimRun p.image s (Sparse.treeM searchP (S2795.skSeedOf sk)) (preSteps+(steps 3+1+(12585569+3)+SFit.lists 3))
      fun t z c => Sr.TopE.Picked 0x3424 0xfa0000 t z.1.top ∧
        (∀ pair, z.1.top = some pair → FitPair (htShape 3) pair) ∧ Fold91.Trace.TopLoop.CacheAt t z.2 ∧
        p.Inputs t sk msg ∧ MemEqOutside (generated :: (SFit.treeFrame 3 false ++ Lower.searchFrame)) s t ∧
        c.blocks ≤ 492598 ∧ c.cycles ≤ preCycles+SFit.layer 3 := by
  obtain ⟨a,m,y,sa,hm,hy,stack,inp,mem,pre⟩ := p.scatter_initial h embeddedAt rbExtAt exitAt lay code sk msg
  have link := p.link h
  have run := Lower.tree_run link.lower (p.init_at h) (p.disp_at h) (p.indexSub_at h) (p.pubSub_at h) (Fold91.split_code (p.sgS_at h)).1 link.route stack pre (by rw [stack]; exact p.driver_of_children h (by decide) children)
  refine (SimRun.steps_then sa run).conseq (Nat.add_le_add_right hm _) ?_
  rintro t z k ⟨c,⟨picked,fit,cache,fr,blocks,cap⟩,_,rfl⟩ _
  rw [stack] at picked
  exact ⟨picked,fit,cache,p.inputs_keep h inp fr,keep_frame mem fr,
    by simpa only [ExecCost.add,Nat.zero_add] using blocks,Nat.add_le_add hy cap⟩
end Parts
end ShrincsGolfCandidate.S2769.Machine.Survive.Starts
namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Packed Retry
open Retry.Lower (W)
open ShrincsGolfCandidate.S2795.Machine.Specs
def MsUSpec (im runtime : Image) : Prop :=
  ∀ (s : MachineState) (l : Fin 4) (tree tr lf cr F : Nat) (ends : List (List Node)),
    s.pc = 0x2fac → l.val < 3 → tree < 2^64 → tr < 2^64 →
    lf < htN (l.val+1) → cr < htCarryT (l.val+1) →
    DataAt runtime.data (dataBase runtime) s → StagedEnds (Setup.plan l tree) s ends →
    s.getReg .x3 = W (Lower.addr l) → s.getReg .x12 = W tree →
    s.getReg .x10 = W (TAG_H_WOTS + (l.val+1)*2^8 + lf*2^12) →
    s.getReg .x11 = W tr → s.getReg .x28 = W cr → s.getReg .x29 = W (RO_META+128*(l.val+1)) →
    s.getReg .x2 = W F → F%8 = 0 → MS_TAB_END+64 ≤ F → F+144 ≤ 0xfa0000 → 0xf91000 ≤ F →
    SimRun im s (fullUP (upCtx (htCtx l tree ends) (htHeight l) (l.val+1) tr lf)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l)) (Lower.price l)
      fun t y c => MemEqOutside (Lower.frame (Setup.plan l tree) F) s t ∧
        t.getReg .x2 = s.getReg .x2 ∧ DataAt runtime.data (dataBase runtime) t ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104532 ≤ Lower.price l ∧
        match y with
        | none => t.pc = outPC ∧ t.getReg .x10 = 0
        | some (pair,ans) => t.pc = 0x2684 ∧ t.getReg .x10 = 1 ∧ PairAt t 0x60000 (htShape l) pair ∧
            WDigs t ((decodeHWotsTarget (l.val+1) cr ans).getD []) (htL (l.val+1))
theorem search_data {im : Image} {s t : MachineState} {d : WalkPlan} {F : Nat}
    (hi : F+144 ≤ 0xfa0000) (lo : 0xfa0000 ≤ dataBase im)
    (bound : dataBase im+im.data.length = MEMORY_BYTES)
    (data : DataAt im.data (dataBase im) s) (fr : MemEqOutside (Lower.frame d F) s t) :
    DataAt im.data (dataBase im) t := by
  intro i hi'
  refine (fr _ ?_).trans (data i hi')
  unfold MEMORY_BYTES at bound
  rw [bv_ofNat_toNat_of_lt (by omega)]
  obtain ⟨_,width,lim,_,last⟩ := d.bounds
  simp [Lower.frame,UB,rootRange,Twins.ranges,Twins.cell,stateAddr]
  omega
theorem msU (p : Starts.Parts) (h : p.Fits) : MsUSpec p.image p.runtime := by
  intro s l tree tr lf cr F ends pos hl _ _ le carry data staged reg word header parent value rowAddr sp al lo hi grid
  obtain ⟨_,ro,book⟩ := p.data_at h data
  obtain ⟨_,tables,_,clip⟩ := p.table_at h data
  have a : Lower.Parent s (Lower.parent l tr lf cr) := ⟨header,parent,value,rowAddr,rfl,ro,tables,clip⟩
  have run := Lower.msU_run_fixed (p.link h).lower (p.disp_at h) (p.indexSub_at h) (p.pubSub_at h)
    (Fold91.split_code (p.sgS_at h)).1 (p.sel_at h) pos hl le carry reg (book l) a staged sp al lo
    (hi.trans (by decide)) hi grid word
  refine run.conseq le_rfl ?_
  rintro t y c ⟨_,fr,stack,count,cap,post⟩ _
  have base : 0xfa0000 ≤ dataBase p.runtime := by
    rw [p.base_addr h]; decide
  exact ⟨fr,stack,search_data hi base (p.layout h).2 data fr,count,cap,post⟩
end ShrincsGolfCandidate.S2769.Machine.Sr.UO
