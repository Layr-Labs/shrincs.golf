import ShrincsGolfCandidate.Bgs4.Machine.Base
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignEmit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

def code : List (BitVec 32) := [0x00167593#32,0x000202b7#32,0x01d2829b#32,0x00a282b3#32,
  0x00b28023#32,0x00150513#32,0x00165613#32,0xfffe8e93#32,0x000e8463#32,0xfddff06f#32,0x00008067#32]
private def preCode := code.take 4
private def postCode := (code.drop 5).take 4
private def backCode := (code.drop 9).take 1
shrincs_block pre := symRun {} preCode 0x2798#64 5
shrincs_block post := symRun {} postCode 0x27ac#64 5
shrincs_block back := symRun {} backCode 0x27bc#64 2

abbrev clob : List Reg := [.x5,.x10,.x11,.x12,.x29]
def addr (i : Nat) := BitVec.ofNat 64 (0x2001d+i)
abbrev range : List (Nat × Nat) := [(0x20018,0x200d8)]
def byte (m : Word) (j : Nat) := BitVec.ofNat 8 (m.getLsbD j).toNat

private theorem addr_small (i : Nat) (hi : i≤184) : (addr i).toNat=0x2001d+i := by
  unfold addr;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem lowByte (m : Word) : (m &&& 1#64).truncate 8 = byte m 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  cases h : m.getLsbD 0 <;> by_cases z : j=0
  all_goals try subst j
  all_goals simp_all [byte,BitVec.getLsbD_one]

private theorem one {img : Image} (loaded : CodeAt img 0x2798#64 code)
    (i k : Nat) (hi : i+k+1≤184) (m : Word) (s : MachineState) (entry : s.pc=0x2798#64)
    (lo : s.getReg .x10=BitVec.ofNat 64 i) (data : s.getReg .x12=m)
    (len : s.getReg .x29=BitVec.ofNat 64 (k+1)) :
    ∃ t, Steps img s 10 10 t ∧
      t.pc=(if k=0 then s.getReg .x1 &&& ~~~1#64 else 0x2798#64) ∧
      t.getReg .x10=BitVec.ofNat 64 (i+1) ∧ t.getReg .x12=m>>>1 ∧
      t.getReg .x29=BitVec.ofNat 64 k ∧ RegsPreserved clob s t ∧
      MemEqOutside range s t ∧
      ∀ a,t.getByte a=(if a=addr i then byte m 0 else s.getByte a) := by
  let u := pre.res.toState s
  have pcode : CodeAt img 0x2798#64 preCode := CodeAt.sub loaded 0 4 (by decide)
  have first : Steps img s 4 4 u := symRun_sound pre pcode s entry trivial
  have dest : u.getReg .x5 = addr i := by
    change s.getReg .x10+0x2001d#64=addr i
    rw [lo,BitVec.add_comm];exact (BitVec.ofNat_add _ _).symm
  have bits : (u.getReg .x11).truncate 8=byte m 0 := by
    change (s.getReg .x12 &&& 1#64).truncate 8=_
    rw [data,lowByte]
  have store : fetch img u = some (.base (.SB .x5 .x11 0#12)) := by
    rw [CodeAt.fetch_at loaded 4 0x00b28023#32 (by decide) u rfl];rfl
  have ad : u.getReg .x5+signExtend12 0#12 = addr i := by rw [dest];exact BitVec.add_zero _
  have valid : accessValid (u.getReg .x5+signExtend12 0#12) 1=true := by
    rw [ad]; apply accessValid_of_nat
    · rw [addr_small i (by omega)];unfold MEMORY_BYTES;omega
    · omega
  let v := (u.setByte (addr i) (byte m 0)).setPC 0x27ac#64
  have upc : u.pc+4#64=0x27ac#64 := rfl
  have push : Steps img u 1 1 v := by
    simpa only [ad,bits,upc] using Steps.of_sb store valid
  have ppost : CodeAt img 0x27ac#64 postCode := CodeAt.sub loaded 5 4 (by decide)
  let w := post.res.toState v
  have next : Steps img v 4 4 w := symRun_sound post ppost v rfl trivial
  have wpc : w.pc=(if k=0 then 0x27c0#64 else 0x27bc#64) := by
    have vl : v.getReg .x29=s.getReg .x29 := rfl
    simp only [w,Result.toState,SymState.toState_pc,post.res,E.eval,BinOp.eval,CmpOp.eval,vl]
    rw [len,BitVec.ofNat_add,BitVec.add_assoc,show 1#64+0xffffffffffffffff#64=0#64 by decide,BitVec.add_zero]
    have hzero : BitVec.ofNat 64 k=0#64 ↔ k=0 := by
      rw [←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k<2^64)];rfl
    simp only [beq_iff_eq,hzero]
  have wi : w.getReg .x10=BitVec.ofNat 64 (i+1) := by
    change s.getReg .x10+1#64=_; rw [lo,BitVec.ofNat_add]
  have wd : w.getReg .x12=m>>>1 := by change s.getReg .x12>>>1=m>>>1;rw [data]
  have wk : w.getReg .x29=BitVec.ofNat 64 k := by
    change s.getReg .x29+0xffffffffffffffff#64=_
    rw [len,BitVec.ofNat_add,BitVec.add_assoc,show 1#64+0xffffffffffffffff#64=0#64 by decide,BitVec.add_zero]
  have axis : RegsPreserved clob s w := by
    have ru : RegsPreserved clob s u := SymState.regsPreserved (by decide) s _
    have rv : RegsPreserved clob u v := fun _ _ => rfl
    have rw' : RegsPreserved clob v w := SymState.regsPreserved (by decide) v _
    exact (ru.trans (c:=clob) rv (by simp) (by simp)).trans rw' (by simp) (by simp)
  have bounds : MemEqOutside range s w := by
    have as := addr_small i (by omega)
    have wu : ∀ a,w.getMem a=(u.setByte (addr i) (byte m 0)).getMem a := fun _ => rfl
    have mr : MemEqOutside range u (u.setByte (addr i) (byte m 0)) := by
      apply setByte_memEqOutside
      intro a ex eq
      have e := ex (0x20018,0x200d8) (by simp)
      rw [eq,alignToDword_toNat,as] at e
      dsimp at e;omega
    exact fun a ha => (wu a).trans (mr a ha)
  have wb : ∀ a,w.getByte a = if a=addr i then byte m 0 else s.getByte a := by
    intro a
    by_cases ha : a=addr i
    · subst a;rw [if_pos rfl];exact getByte_setByte_eq u _ _
    · rw [if_neg ha];exact getByte_setByte_ne u _ _ _ ha
  by_cases hk : k=0
  · have pc := wpc.trans (if_pos hk)
    let z := w.setPC (w.getReg .x1 &&& ~~~1#64)
    have final : Steps img w 1 1 z := Steps.of_ret loaded 10 (by decide) w pc
    have rz : RegsPreserved clob w z := setPC_regsPreserved _ _ _
    have zr (r : Reg) : z.getReg r=w.getReg r := MachineState.getReg_setPC
    have zm (a : Word) : z.getMem a=w.getMem a := MachineState.getMem_setPC
    refine ⟨z,((first.trans push).trans next).trans final,?_,(zr _).trans wi,(zr _).trans wd,(zr _).trans wk,
      axis.trans rz (by simp) (by simp),fun a h => (zm a).trans (bounds a h),?_⟩
    · dsimp only [z,MachineState.setPC]
      rw [axis .x1 (by decide),if_pos hk]
    · intro a;rw [MachineState.getByte,zm];exact wb a
  · have pc := wpc.trans (if_neg hk)
    have bkcode : CodeAt img 0x27bc#64 backCode := CodeAt.sub loaded 9 1 (by decide)
    have go : Steps img w 1 1 (back.res.toState w) := symRun_sound back bkcode w pc trivial
    have rb : RegsPreserved [] w (back.res.toState w) := SymState.regsPreserved (by decide) w _
    have mb : ∀ a,(back.res.toState w).getMem a=w.getMem a := SymState.memEq_of_nil rfl w _
    refine ⟨_,((first.trans push).trans next).trans go,?_,(rb .x10 (by simp)).trans wi,(rb .x12 (by simp)).trans wd,(rb .x29 (by simp)).trans wk,?_,
      fun a h => (mb a).trans (bounds a h),?_⟩
    · rw [if_neg hk];rfl
    · exact axis.trans rb (by simp) (by simp)
    · intro a;rw [MachineState.getByte,mb];exact wb a

/-- Sign stores exactly one little-endian flag byte per opening and advances the
    opening index. The same specification covers chain masks and authentication masks. -/
theorem emit {img : Image} (loaded : CodeAt img 0x2798#64 code) (n : Nat) :
    ∀ (i : Nat) (m : Word) (s : MachineState), 0<n → i+n≤184 →
    s.pc=0x2798#64 → s.getReg .x10=BitVec.ofNat 64 i → s.getReg .x12=m →
    s.getReg .x29=BitVec.ofNat 64 n →
    ∃ t, Steps img s (10*n) (10*n) t ∧ t.pc=s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10=BitVec.ofNat 64 (i+n) ∧ t.getReg .x12=m>>>n ∧ t.getReg .x29=0#64 ∧
      RegsPreserved clob s t ∧ MemEqOutside range s t ∧
      ∀ a,t.getByte a = if 0x2001d+i≤a.toNat ∧ a.toNat<0x2001d+i+n
        then byte m (a.toNat-(0x2001d+i)) else s.getByte a := by
  induction n with
  | zero => intro i m s hp;omega
  | succ k ih =>
    intro i m s _ bound pc li data len
    obtain ⟨u,st,next,ui,um,uk,regs,frame,bytes⟩ :=
      one loaded i k (by omega) m s pc li data len
    have small := addr_small i (by omega)
    have eqAddr (a : Word) : a=addr i ↔ a.toNat=0x2001d+i := by rw [←BitVec.toNat_inj,small]
    cases k with
    | zero =>
      rw [if_pos rfl] at next
      refine ⟨u,st,next,ui,um,uk,regs,frame,?_⟩
      intro a
      simp only [bytes,eqAddr]
      by_cases eq : a.toNat=0x2001d+i
      · simp [eq]
      · simp only [if_neg eq,if_neg (by omega : ¬(0x2001d+i≤a.toNat ∧ a.toNat<0x2001d+i+1))]
    | succ k =>
      rw [if_neg (by omega)] at next
      obtain ⟨t,tail,ret,ti,tm,tk,rt,ft,bt⟩ :=
        ih (i+1) (m>>>1) u (by omega) (by omega) next ui um uk
      have lenEq : i+1+(k+1)=i+(k+1+1) := by omega
      refine ⟨t,Steps.of_eq (st.trans tail) (by omega) (by omega),ret.trans (congrArg (fun x : Word => x &&& ~~~1#64) (regs .x1 (by decide))),
        lenEq ▸ ti,?_,tk,regs.trans rt (by simp) (by simp),frame.trans ft,?_⟩
      · rw [tm];apply BitVec.eq_of_getLsbD_eq
        intro j _;simp only [BitVec.getLsbD_ushiftRight];congr 1;omega
      · intro a
        simp only [bt,bytes,eqAddr]
        by_cases eq : a.toNat=0x2001d+i
        · simp [eq]
        · by_cases rest : 0x2001d+(i+1)≤a.toNat ∧ a.toNat<0x2001d+(i+1)+(k+1)
          · rw [if_pos rest,if_pos (by omega : 0x2001d+i≤a.toNat ∧ a.toNat<0x2001d+i+(k+1+1))]
            unfold byte;rw [BitVec.getLsbD_ushiftRight];congr 3;omega
          · rw [if_neg rest,if_neg eq,if_neg (by omega : ¬(0x2001d+i≤a.toNat ∧ a.toNat<0x2001d+i+(k+1+1)))]

#print axioms emit

end ShrincsGolfCandidate.Bgs4.Machine.WidthSignEmit
