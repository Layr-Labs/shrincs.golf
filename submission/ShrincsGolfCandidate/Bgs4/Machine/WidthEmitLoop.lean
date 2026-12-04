import ShrincsGolfCandidate.Bgs4.Machine.WidthEmitCore
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthEmit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 24000
set_option maxHeartbeats 1600000

abbrev Mem := Word → Word
def counter (mem : Mem) : Word := (extractWord32 (mem 0x20020#64) 0).zeroExtend 64
def wid (mask : Word) : Word := (mask &&& 1#64) ^^^ 1#64
def insert (val bit : Word) (pos : Nat) : Word :=
  (val &&& ((1#64 <<< pos) ^^^ 0xffffffffffffffff#64)) ||| (bit <<< pos)
def stepMem (mem : Mem) (i m : Word) (a : Word) : Word :=
  let c := counter mem
  let p := blockAt 3040#64 i
  if a=p then
    let selected := (mem (blockAt 0x20000#64 c) >>> (c.toNat%64)) &&&
      (wid m &&& (if BitVec.ult c 119#64 then 1#64 else 0#64))
    insert (mem p) selected (i.toNat%64)
  else if a=0x20020#64 then replaceWord32 (mem a) 0 ((c+wid m).truncate 32)
  else mem a

theorem nextMem_eq (s : MachineState) : nextMem s = stepMem s.getMem (s.getReg .x10) (s.getReg .x12) := by
  funext a
  by_cases ha : a=blockAt 3040#64 (s.getReg .x10)
  · simp only [nextMem,stepMem,ha,if_true];rfl
  · by_cases hb : a=0x20020#64
    · subst a; simp only [nextMem,stepMem,if_neg ha,if_true];rfl
    · simp only [nextMem,stepMem,if_neg ha,if_neg hb]

def runMem : Nat → Mem → Word → Word → Mem
  | 0, mem, _, _ => mem
  | n+1, mem, i, m => runMem n (stepMem mem i m) (i+1#64) (m>>>1)

theorem wid_bit (m : Word) : wid m = if m.getLsbD 0 then 0#64 else 1#64 := by
  unfold wid; rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]; cases m.getLsbD 0 <;> rfl

theorem counter_step (mem : Mem) (i m : Word) (hi : i.toNat<184) (hc : (counter mem).toNat≤184) :
    (counter (stepMem mem i m)).toNat = (counter mem).toNat + (wid m).toNat := by
  have ha : 0x20020#64 ≠ blockAt 3040#64 i := by
    intro h
    have := congrArg BitVec.toNat h
    have hh := (show (blockAt 3040#64 i).toNat = i.toNat/64*8+3040 from by
      simp only [blockAt,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]; change (i.toNat/64*8%2^64+3040)%2^64 = _;omega)
    rw [hh] at this;change 131104=_ at this;omega
  have hw : (wid m).toNat≤1 := by rw [wid_bit]; split <;> decide
  change ((extractWord32 (stepMem mem i m 0x20020#64) 0).zeroExtend 64).toNat = _
  rw [stepMem,if_neg ha,if_pos rfl,extractWord32_replaceWord32_eq _ _ _ (by decide)]
  simp only [BitVec.toNat_setWidth,BitVec.toNat_add];omega

def tailCode : List (BitVec 32) := [0x000e8463#32,0xf85ff06f#32,0x00008067#32]
shrincs_block branchBlock := symRun {} tailCode 0x23a4#64 1
shrincs_block againBlock := symRun {} [0xf85ff06f#32] 0x23a8#64 1

def loopCode := body++tailCode

def clobs : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x29,.x31]

/-- Exact memory transformation of the verifier's whole sparse-bit loop. Each bit consumes
one output slot. Only wide slots advance the compressed-input cursor. -/
theorem loop {img : Image} (code : CodeAt img 0x232c#64 loopCode) :
    ∀ (n : Nat) (s : MachineState) (i : Nat) (m : Word),
    0 < n → i+n ≤ 184 → (counter s.getMem).toNat ≤ i →
    s.pc=0x232c#64 → s.getReg .x10=BitVec.ofNat 64 i → s.getReg .x12=m → s.getReg .x29=BitVec.ofNat 64 n →
    ∃ t, Steps img s (32*n) (32*n) t ∧ t.pc=s.getReg .x1 &&& 0xfffffffffffffffe#64 ∧
      t.getReg .x10=BitVec.ofNat 64 (i+n) ∧ RegsPreserved clobs s t ∧
      t.getMem=runMem n s.getMem (BitVec.ofNat 64 i) m := by
  have sub : CodeAt img 0x232c#64 body := CodeAt.sub code 0 30 (by decide)
  have br : CodeAt img 0x23a4#64 tailCode := by exact CodeAt.sub code 30 3 (by decide)
  have again : CodeAt img 0x23a8#64 [0xf85ff06f#32] := by exact CodeAt.sub code 31 1 (by decide)
  intro n; induction n with
  | zero => intros;omega
  | succ k ih =>
    intro s i m hn hi hc pc xi xm xn
    have hival : (s.getReg .x10).toNat=i := by rw [xi,BitVec.toNat_ofNat];omega
    obtain ⟨u,su,pu,ui,um,un,ru,mu⟩ := executed sub s pc (by omega) (by change (counter s.getMem).toNat≤184;omega)
    have eu : u.getMem=stepMem s.getMem (BitVec.ofNat 64 i) m := by
      funext a;rw [mu,nextMem_eq,xi,xm]
    have uidx : u.getReg .x10=BitVec.ofNat 64 (i+1) := by rw [ui,xi];exact bv_ofNat_add i 1
    have un' : u.getReg .x29=BitVec.ofNat 64 k := by rw [un,xn];apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub,BitVec.toNat_ofNat];omega
    have cu : (counter u.getMem).toNat ≤ i+1 := by
      rw [eu,counter_step _ _ _ (by rw [BitVec.toNat_ofNat];omega) (by omega),wid_bit]
      split <;> simp <;> omega
    let v := branchBlock.res.toState u
    have st : Steps img u 1 1 v := symRun_sound branchBlock br u pu trivial
    have regs : ∀ r,v.getReg r=u.getReg r := by intro r;cases r <;> rfl
    have mem : v.getMem=u.getMem := by funext a;exact SymState.memEq_of_nil rfl u _ a
    have npc : v.pc=if k=0 then 0x23ac#64 else 0x23a8#64 := by
      change (if u.getReg .x29 == 0#64 then 0x23ac#64 else 0x23a8#64) = _
      rw [un']; by_cases hk : k=0
      · simp [hk]
      · have hne : BitVec.ofNat 64 k ≠ 0#64 := by intro hh;have := congrArg BitVec.toNat hh; simp only [BitVec.toNat_ofNat,BitVec.toNat_zero] at this;omega
        simp [hk,hne]
    cases k with
    | zero =>
      rw [if_pos rfl] at npc
      have sr := Steps.of_ret br 2 (by decide) v npc
      let t := v.setPC (v.getReg .x1 &&& ~~~1#64)
      refine ⟨t, Steps.of_eq ((su.trans st).trans sr) (by omega) (by omega), ?_,?_,?_,?_⟩
      · change v.getReg .x1 &&& _ = _;rw [regs,ru .x1 (by decide)];rfl
      · exact (regs .x10).trans uidx
      · intro r hr;exact (regs r).trans (ru r hr)
      · exact mem.trans eu
    | succ k =>
      rw [if_neg (by omega)] at npc
      let w := againBlock.res.toState v
      have sw : Steps img v 1 1 w := symRun_sound againBlock again v npc trivial
      have wpc : w.pc=0x232c#64 := rfl
      have wr : ∀ r,w.getReg r=v.getReg r := by intro r;cases r <;> rfl
      have wm : w.getMem=v.getMem := by funext a;exact SymState.memEq_of_nil rfl v _ a
      have uw : ∀ r,w.getReg r=u.getReg r := fun r => (wr r).trans (regs r)
      have mw := wm.trans mem
      obtain ⟨t,tail,tp,ti,tr,tm⟩ := ih w (i+1) (m>>>1) (by omega) (by omega) (by rwa [mw]) wpc
        ((uw .x10).trans uidx) (by rw [uw,um,xm]) ((uw .x29).trans un')
      refine ⟨t, Steps.of_eq (((su.trans st).trans sw).trans tail) (by omega) (by omega),?_,?_,?_,?_⟩
      · rw [tp,uw,ru .x1 (by decide)]
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ti
      · intro r hr;exact (tr r hr).trans ((uw r).trans (ru r hr))
      · rw [tm,mw,eu];simp only [runMem,bv_ofNat_add]

end ShrincsGolfCandidate.Bgs4.Machine.WidthEmit
#print axioms ShrincsGolfCandidate.Bgs4.Machine.WidthEmit.loop
