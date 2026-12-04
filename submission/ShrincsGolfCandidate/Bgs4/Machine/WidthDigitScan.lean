import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.WidthBook
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthDigitScan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxHeartbeats 500000
set_option maxRecDepth 10000

def code : List (BitVec 32) := [0x01300e13#32, 0x008e1e13#32, 0x01de0733#32, 0x00000613#32, 0x00000693#32, 0x00100f93#32, 0x000e4283#32, 0x01e2c333#32, 0x00137313#32, 0x00134313#32, 0x005032b3#32, 0x00537333#32, 0x006686b3#32, 0x40600333#32, 0x01f37333#32, 0x00666633#32, 0x001f9f93#32, 0x001e0e13#32, 0xfcee68e3#32, 0x00300293#32, 0x0051b2b3#32, 0x00828293#32, 0x0256e863#32]
private def initCode := code.take 6
private def bodyCode := (code.drop 7).take 12
private def testCode := (code.drop 19).take 4
shrincs_block initBlock := symRun {} initCode 0x1000#64 7
shrincs_block bodyBlock := symRun {} bodyCode 0x1000#64 13
shrincs_block testBlock := symRun {} testCode 0x1000#64 5

def ptr (n : Nat) : Word := 0x1300#64+BitVec.ofNat 64 n
def flag (v par : Word) : Word := (((v ^^^ par) &&& 1#64) ^^^ 1#64) &&&
  (if BitVec.ult 0#64 v then 1#64 else 0#64 : Word)
def tally (f : Nat → Word) : Nat → Word
  | 0 => 0
  | n+1 => tally f n + f n
def lane : Nat → Word
  | 0 => 1
  | n+1 => lane n <<< 1
def mask (f : Nat → Word) : Nat → Word
  | 0 => 0
  | n+1 => mask f n ||| ((0#64-f n) &&& lane n)

private theorem ptr_succ (j : Nat) : ptr j + 1#64=ptr (j+1) := by
  simp only [ptr,BitVec.add_assoc,BitVec.ofNat_add]

private theorem ptr_toNat (j : Nat) (h:j≤23) : (ptr j).toNat = 0x1300+j := by
  simp only [ptr,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

private theorem relpc (a b j k : Word) : a+(b+j-k)=b+(j+a-k) := by
  simp only [BitVec.sub_eq_add_neg];ac_rfl

abbrev bodyClob : List Reg := [.x5,.x6,.x12,.x13,.x28,.x31]
abbrev clob : List Reg := [.x5,.x6,.x12,.x13,.x14,.x28,.x31]
def At (s : MachineState) (base : Word) (n i : Nat) (par : Word) (f : Nat → Word) : Prop :=
  s.pc=base+24 ∧ s.getReg .x28=ptr i ∧ s.getReg .x14=ptr n ∧ s.getReg .x30=par ∧
  s.getReg .x12=mask f i ∧ s.getReg .x13=tally f i ∧ s.getReg .x31=lane i

private theorem digit {img : Image} {base : Word} (loaded : CodeAt img base code) (n i : Nat)
    (hi : i<n) (hn : n≤23) (par : Word) (f : Nat → Word) (s : MachineState) (atS : At s base n i par f)
    (data : flag ((s.getByte (ptr i)).zeroExtend 64) par = f i) :
    ∃ t, Steps img s 13 13 t ∧
      t.pc=(if i+1<n then base+24 else base+76) ∧
      t.getReg .x28=ptr (i+1) ∧ t.getReg .x14=ptr n ∧ t.getReg .x30=par ∧
      t.getReg .x12=mask f (i+1) ∧ t.getReg .x13=tally f (i+1) ∧ t.getReg .x31=lane (i+1) ∧
      RegsPreserved clob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨pc,hp,he,hpar,hm,hc,hl⟩ := atS
  have op : fetch img s=some (.base (.LBU .x5 .x28 0#12)) := by
    rw [CodeAt.fetch_at loaded 6 0x000e4283#32 (by decide) s pc];rfl
  have valid : accessValid (s.getReg .x28+signExtend12 0#12) 1=true := by
    rw [hp]; change accessValid (ptr i+0#64) 1=true
    rw [BitVec.add_zero]
    apply accessValid_of_nat _ 1
    · rw [ptr_toNat _ (by omega)]; unfold MEMORY_BYTES;omega
    · omega
  let d := ((s.getByte (ptr i)).zeroExtend 64 : Word)
  let u := (s.setReg .x5 d).setPC (s.pc+4#64)
  have fetchD : Steps img s 1 1 u := by
    simpa only [hp,show signExtend12 0#12=0#64 from rfl,BitVec.add_zero] using (Steps.of_lbu op valid)
  have bodyAt : CodeAt img (base+28#64) bodyCode := CodeAt.sub loaded 7 12 (by decide)
  have upc : u.pc=base+28#64 := by change s.pc+4#64=_;rw [pc,BitVec.add_assoc];rfl
  let t := bodyBlock.res.st.toState u (bodyBlock.res.pc.eval u + (base+28#64-0x1000#64))
  have run : Steps img u 12 12 t := symRun_reloc bodyBlock (by decide) bodyAt u upc trivial
  have ru : RegsPreserved [.x5] s u := by
    intro r nr
    change ((s.setReg .x5 d).setPC _).getReg r=_
    rw [MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ (by intro e;subst e;simp at nr)]
  have rt : RegsPreserved bodyClob u t :=
    SymState.regsPreserved (by decide : regFilePreserved bodyClob bodyBlock.res.st.regs=true) u _
  have ud : u.getReg .x5=d := by
    simp only [u,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ .x0)]
  have up : u.getReg .x28=ptr i := (ru .x28 (by decide)).trans hp
  have ue : u.getReg .x14=ptr n := (ru .x14 (by decide)).trans he
  have uv : u.getReg .x30=par := (ru .x30 (by decide)).trans hpar
  have um : u.getReg .x12=mask f i := (ru .x12 (by decide)).trans hm
  have uc : u.getReg .x13=tally f i := (ru .x13 (by decide)).trans hc
  have ul : u.getReg .x31=lane i := (ru .x31 (by decide)).trans hl
  have inc : u.getReg .x28+1#64=ptr (i+1) := up ▸ ptr_succ i
  refine ⟨t,fetchD.trans run,?_,?_,(rt .x14 (by decide)).trans ue, (rt .x30 (by decide)).trans uv,?_,?_,?_,?_,?_⟩
  · change (if BitVec.ult (u.getReg .x28+1#64) (u.getReg .x14) then 0xffc#64 else 0x1030#64) +
      (base+28#64-0x1000#64) = _
    rw [inc,ue,BitVec.ult_eq_decide,ptr_toNat _ (by omega),ptr_toNat _ hn]
    by_cases h : i+1<n
    · rw [if_pos h,if_pos (decide_eq_true (by omega)),relpc];rfl
    · rw [if_neg h,if_neg (by simp only [decide_eq_true_eq];omega),relpc];rfl
  · exact inc
  · change u.getReg .x12 ||| ((0#64-flag (u.getReg .x5) (u.getReg .x30)) &&& u.getReg .x31) = _
    rw [ud,uv,um,ul,data];rfl
  · change u.getReg .x13 + flag (u.getReg .x5) (u.getReg .x30) = _
    rw [ud,uv,uc,data];rfl
  · change u.getReg .x31 <<< 1 = _;rw [ul];rfl
  · apply ru.trans rt <;> decide
  · intro a
    exact (SymState.memEq_of_nil (st:=bodyBlock.res.st) rfl u _ a).trans rfl

private def Finished (t : MachineState) (base : Word) (n : Nat) (par : Word) (f : Nat → Word) : Prop :=
  t.pc=base+76 ∧ t.getReg .x28=ptr n ∧ t.getReg .x14=ptr n ∧ t.getReg .x30=par ∧
  t.getReg .x12=mask f n ∧ t.getReg .x13=tally f n ∧ t.getReg .x31=lane n

private theorem loop {img : Image} {base : Word} (loaded : CodeAt img base code)
    (n : Nat) (bound : n≤23) (par : Word) (f : Nat → Word) :
    ∀ rem i (s : MachineState), 0<rem → i+rem=n → At s base n i par f →
    (∀ j<n, flag ((s.getByte (ptr j)).zeroExtend 64) par = f j) →
    ∃ t, Steps img s (13*rem) (13*rem) t ∧ Finished t base n par f ∧
      RegsPreserved clob s t ∧ ∀ a,t.getMem a=s.getMem a := by
  intro rem
  induction rem with
  | zero => intro i s hn;omega
  | succ k ih =>
    intro i s _ hb state data
    have hi : i<n := by omega
    obtain ⟨t,st,pc,hp,he,hpar,hm,hc,hl,regs,mem⟩ := digit loaded n i hi bound par f s state (data i hi)
    cases k with
    | zero =>
      have done : i+1=n := by omega
      subst n
      rw [if_neg (by omega)] at pc
      exact ⟨t,st,⟨pc,hp,he,hpar,hm,hc,hl⟩,regs,mem⟩
    | succ k =>
      have more : i+1<n := by omega
      rw [if_pos more] at pc
      have data' : ∀ j<n,flag ((t.getByte (ptr j)).zeroExtend 64) par=f j := by
        intro j hj
        simpa only [MachineState.getByte,mem] using data j hj
      obtain ⟨u,tail,finalP,fr,mem'⟩ :=
        ih (i+1) t (by omega) (by omega) ⟨pc,hp,he,hpar,hm,hc,hl⟩ data'
      exact ⟨u,Steps.of_eq (st.trans tail) (by omega) (by omega),finalP,
        regs.trans fr (by simp) (by simp),fun a => (mem' a).trans (mem a)⟩

/-- Scan one of the four validated WOTS tapes. The little-endian mask and tally
    are computed over the actual bytes at 0x1300. The next instruction is either
    the original failure continuation (+136) or the call to emit the mask (+92). -/
theorem scan {img : Image} {base : Word} (loaded : CodeAt img base code)
    (n : Nat) (positive : 0<n) (bound : n≤23) (par : Word) (s : MachineState)
    (pc : s.pc=base) (len : s.getReg .x29=BitVec.ofNat 64 n)
    (parity : s.getReg .x30=par) :
    let f := fun j => flag ((s.getByte (ptr j)).zeroExtend 64) par
    let min := (if BitVec.ult (s.getReg .x3) 3#64 then 1#64 else 0#64)+8#64
    ∃ t, Steps img s (10+13*n) (10+13*n) t ∧
      t.pc=(if BitVec.ult (tally f n) min then base+136 else base+92) ∧
      t.getReg .x12=mask f n ∧ t.getReg .x13=tally f n ∧
      RegsPreserved clob s t ∧ ∀ a,t.getMem a=s.getMem a := by
  dsimp only
  let f := fun j => flag ((s.getByte (ptr j)).zeroExtend 64) par
  let u := initBlock.res.st.toState s (initBlock.res.pc.eval s + (base-0x1000#64))
  have initAt : CodeAt img base initCode := by
    simpa [initCode] using (CodeAt.sub loaded 0 6 (by decide))
  have first : Steps img s 6 6 u := symRun_reloc initBlock (by decide) initAt s pc trivial
  have ru : RegsPreserved clob s u :=
    SymState.regsPreserved (by decide : regFilePreserved clob initBlock.res.st.regs=true) s _
  have mu : ∀ a,u.getMem a=s.getMem a := fun _ => rfl
  have hu : At u base n 0 par f := by
    refine ⟨?_,rfl,?_,(ru .x30 (by decide)).trans parity,rfl,rfl,rfl⟩
    · change 0x1018#64+(base-0x1000#64)=base+24
      have h := relpc 0x1018#64 base 0#64 0x1000#64
      change 0x1018#64+(base-0x1000#64)=base+24#64
      simpa only [BitVec.add_zero,BitVec.zero_add,show 0x1018#64-0x1000#64=24#64 by decide] using h
    · change s.getReg .x29+0x1300#64=ptr n
      rw [len,BitVec.add_comm];rfl
  have du : ∀ j<n, flag ((u.getByte (ptr j)).zeroExtend 64) par=f j := by intros;rfl
  obtain ⟨v,mid,⟨vp,_,_,_,vm,vc,_⟩,rv,mv⟩ := loop loaded n bound par f n 0 u positive (by simp) hu du
  let t := testBlock.res.st.toState v (testBlock.res.pc.eval v + (base+76#64-0x1000#64))
  have testAt : CodeAt img (base+76#64) testCode := CodeAt.sub loaded 19 4 (by decide)
  have last : Steps img v 4 4 t := symRun_reloc testBlock (by decide) testAt v vp trivial
  have rt : RegsPreserved [.x5] v t :=
    SymState.regsPreserved (by decide : regFilePreserved [.x5] testBlock.res.st.regs=true) v _
  have vl : v.getReg .x3=s.getReg .x3 := (rv .x3 (by decide)).trans (ru .x3 (by decide))
  refine ⟨t,Steps.of_eq ((first.trans mid).trans last) (by omega) (by omega),?_,
    (rt .x12 (by decide)).trans vm,(rt .x13 (by decide)).trans vc,?_,fun a => (mv a).trans (mu a)⟩
  · change (if BitVec.ult (v.getReg .x13) ((if BitVec.ult (v.getReg .x3) 3#64 then 1#64 else 0#64)+8#64)
        then 0x103c#64 else 0x1010#64) + (base+76#64-0x1000#64) = _
    rw [vc,vl]
    split_ifs <;> rw [relpc] <;> rfl
  · exact (ru.trans (c:=clob) rv (by simp) (by simp)).trans rt (by simp) (by decide)

#print axioms scan

end ShrincsGolfCandidate.Bgs4.Machine.WidthDigitScan
