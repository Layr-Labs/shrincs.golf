-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.Upstream.Rv64Machine
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 6000000
set_option maxRecDepth 36000
section
namespace A156.Clock.Local
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio
structure Slice {T : Type} (p : Plan T) where
  outside : T
  enter : T
  need : T→ Nat→ MachineState→ Prop
  at_entry : ∀ pc,p.mark pc=enter ↔ pc=0x2748
  at_branch : p.mark 0x3364=outside
  reads : ∀ s l,LocalReads s l→ need (p.mark s.pc) l s
variable {T : Type} [DecidableEq T] {p : Plan T} (sl : Slice p)
def Slice.policy (site : T) (f : Nat→ Nat) : Policy p where
 require:=sl.need
 move q l s:=if q=sl.outside then follow l s else l
 debit q _:=hit site q
 refill q l:=if q=sl.enter then f l else 0
theorem Slice.sound (site : T) (f : Nat→ Nat) (pc : Nat)
   (atPc : p.mark (word pc)=site) :
   Sound (sl.policy site f) (observe pc) (entry f):=by
 constructor
 intro s l obs
 refine ⟨sl.reads _ _ obs,?_,observe_at atPc s l,?_⟩
 · simp only [Slice.policy]
   split
   · rfl
   next hn =>
     have hne : s.pc ≠ 0x3364:=fun he=>hn (he ▸ sl.at_branch)
     exact (if_neg hne).symm
 · simp only [Slice.policy,entry,sl.at_entry,le_refl]
theorem Slice.bound (site : T) (f : Nat→ Nat) (pc : Nat)
  (atPc : p.mark (word pc)=site)
  (scan : Scale.scan p 4096 verifyImage.code=true)
  (balance : Balance (sl.policy site f))
  {im : Image} (code : im.code=verifyImage.code)
  (h : Hash) (n : Nat) (s : MachineState) (start : s.pc=4096)
  (obs : Disciplined h im s) (init : balance.inv (p.mark 4096) 0 s 0) :
  (seen h im n s).count pc ≤ f 0 + (f 1 + (f 2 + f 3)):=by
 have charge:=account code scan (sl.sound site f pc atPc) balance h n s start obs 0 init
 rw [counted,zero_add] at charge
 exact charge.trans (Order.all_layers code h n s start obs f)
end A156.Clock.Local
end
section
namespace A156.EntryReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter A156.Yukon
open A156.Clock A156.Clock.Ratio A156.Clock.Local A156.Clock.Local.Data
open ShrincsGolfCandidate.M167_2832.Machine.Rv
theorem writeHash_getMem_ne (s : MachineState) (ans : BitVec 256) (a : Word)
  (h0 : a ≠ s.getReg .x12)
  (h1 : a ≠ s.getReg .x12 + 8)
  (h2 : a ≠ s.getReg .x12 + 16)
  (h3 : a ≠ s.getReg .x12 + 24) :
  (writeHash s ans).getMem a=s.getMem a:=by
 unfold writeHash
 rw [MachineState.getMem_setPC]
 change ((((s.setMem (s.getReg .x12) _).setMem (s.getReg .x12 + 8) _).setMem
   (s.getReg .x12 + 8 + 8) _).setMem (s.getReg .x12 + 8 + 8 + 8) _).getMem a=s.getMem a
 have h2' : s.getReg .x12 + 8 + 8 = s.getReg .x12 + 16 := by
  rw [BitVec.add_assoc]; rfl
 have h3' : s.getReg .x12 + 8 + 8 + 8 = s.getReg .x12 + 24 := by
  rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
 rw [h3',h2',
  MachineState.getMem_setMem_ne h3,
  MachineState.getMem_setMem_ne h2,
  MachineState.getMem_setMem_ne h1,
  MachineState.getMem_setMem_ne h0]
theorem writeHash_getMem_outside (s : MachineState) (ans : BitVec 256) (a : Word)
   (hsafe : (s.getReg .x12).toNat + 32 ≤ 2 ^ 64)
   (hout : a.toNat < (s.getReg .x12).toNat∨(s.getReg .x12).toNat + 32 ≤ a.toNat) :
   (writeHash s ans).getMem a=s.getMem a:=by
 have hne : ∀ c : Nat,c < 32→ a ≠ s.getReg .x12 + BitVec.ofNat 64 c:=by
   intro c hc he
   have hv:=congrArg BitVec.toNat he
   rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
     Nat.mod_eq_of_lt (by omega)] at hv
   omega
 exact writeHash_getMem_ne s ans a
   (by intro he; rw [he] at hout; omega)
   (hne 8 (by decide)) (hne 16 (by decide)) (hne 24 (by decide))
theorem store_getMem_ne (s : MachineState) (k : StoreKind) (addr v a : Word)
  (hval : accessValid addr k.width=true)
  (hne : a ≠ alignToDword addr) :
  (k.write s addr v).getMem a=s.getMem a:=by
 cases k with
 | d =>
  unfold StoreKind.write
  have hmod : addr.toNat % 8=0:=by
   simp only [accessValid,StoreKind.width,Bool.and_eq_true] at hval
   exact of_decide_eq_true hval.2
  have hal : alignToDword addr=addr:=by
   apply BitVec.eq_of_toNat_eq
   rw [alignToDword_toNat,hmod,Nat.sub_zero]
  rw [hal] at hne
  exact MachineState.getMem_setMem_ne hne
 | w | h | b =>
  rw [StoreKind.write_sub s addr v _ (by decide)]
  exact MachineState.getMem_setMem_ne hne
theorem store_getMem_outside (s : MachineState) (k : StoreKind) (addr v a : Word)
  (hval : accessValid addr k.width=true)
  (ha8 : a.toNat % 8=0)
  (hout : addr.toNat < a.toNat∨a.toNat + 8 ≤ addr.toNat) :
  (k.write s addr v).getMem a=s.getMem a:=by
 apply store_getMem_ne s k addr v a hval
 intro he
 have hv:=congrArg BitVec.toNat he
 rw [alignToDword_toNat] at hv
 omega
theorem extractWord32_replaceWord32_same (w : Word) (pos : Nat) (hpos : pos < 2) (v : BitVec 32) :
  extractWord32 (replaceWord32 w pos v) pos=v:=by
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 unfold extractWord32 replaceWord32
 simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
  BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
  hi,decide_true,Bool.true_and]
 have hlt64 : pos * 32 + i < 64:=by omega
 have hge : ¬ (pos * 32 + i < pos * 32):=by omega
 have hsub : pos * 32 + i - pos * 32=i:=by omega
 have hi64 : i < 64:=by omega
 have hmask : (4294967295#64).getLsbD i=true:=by
  have : i < 32:=hi
  interval_cases i <;> decide
 simp [hlt64,hge,hsub,hi,hi64,hmask]
theorem extractWord32_replaceWord32_other (w : Word) (p q : Nat)
   (hp : p < 2) (hq : q < 2) (hne : p ≠ q) (v : BitVec 32) :
   extractWord32 (replaceWord32 w p v) q=extractWord32 w q:=by
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 unfold extractWord32 replaceWord32
 simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
   BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
   hi,decide_true,Bool.true_and]
 rcases (show p=0∧q=1∨p=1∧q=0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 · have hlt64 : 32 + i < 64 := by omega
   have hmask : (4294967295#64).getLsbD (32 + i)=false:=by
     interval_cases i <;> decide
   simp [hlt64]
   intro _; exact hmask
 · have hi64 : i < 64 := by omega
   simp [hi64,hi]
theorem getWord32_store_w_same (s : MachineState) (addr v : Word) (h4 : addr.toNat % 4=0) :
  (StoreKind.w.write s addr v).getWord32 addr=v.truncate 32:=by
 unfold StoreKind.write MachineState.setWord32 MachineState.getWord32
 rw [MachineState.getMem_setMem_eq]
 have hpos : byteOffset addr / 4 < 2:=by rw [byteOffset_eq]; omega
 exact extractWord32_replaceWord32_same _ _ hpos _
theorem getWord32_store_w_other (s : MachineState) (addr v a : Word)
  (hal : alignToDword a=alignToDword addr)
  (hne : byteOffset addr / 4 ≠ byteOffset a / 4) :
  (StoreKind.w.write s addr v).getWord32 a=s.getWord32 a:=by
 unfold StoreKind.write MachineState.setWord32 MachineState.getWord32
 rw [hal,MachineState.getMem_setMem_eq]
 have hp : byteOffset addr / 4 < 2:=by rw [byteOffset_eq]; omega
 have hq : byteOffset a / 4 < 2:=by rw [byteOffset_eq]; omega
 exact extractWord32_replaceWord32_other _ _ _ hp hq hne _
theorem getWord32_setPC (s : MachineState) (pc a : Word) :
  (s.setPC pc).getWord32 a=s.getWord32 a:=by
 unfold MachineState.getWord32
 rw [MachineState.getMem_setPC]
private def mSrcEq (x y : Src) : Bool :=
 match x,y with
 | .reg a,.reg b=>decide (a=b)
 | .imm a,.imm b=>decide (a=b)
 | .pc,.pc=>true
 | _,_=>false
private theorem mSrc_eq {x y : Src} (h : mSrcEq x y=true) : x=y:=by
  cases x <;> cases y <;> simp_all [mSrcEq]
inductive MRule (T : Type)
 | pass (live : List Reg) (storeOk : StoreKind→ Reg→ Word→ Bool) (ecallOk : Bool) (dest : List T)
 | alu (rd : Reg) (op : BinOp) (x y : Src) (dst : T)
 | branch (op : CmpOp) (a b : Reg) (yes no : T)
 | load (k : LoadKind) (rd rs : Reg) (off : Word) (dst : T)
 | store (k : StoreKind) (rs1 rs2 : Reg) (off : Word) (dst : T)
structure MPlan (T : Type) where
 mark : Word→ T
 rule : T→ MRule T
variable {T : Type} [DecidableEq T]
def MRule.valid (mark : Word→ T) (pc : Word) (i : Instruction) (m : Micro) : MRule T→ Bool
 | .pass live storeOk _ dest =>
   (match update m with | none=>true | some rd=>decide (rd ∉ live)) &&
   (match m with
     | .store k rs1 _ off=>storeOk k rs1 off
     | _=>true) &&
   (match A156.Control.succs pc i with
     | some xs=>xs.all (fun x=>decide (mark x ∈ dest))
     | none=>false)
 | .alu rd op x y j =>
   match m with
   | .alu rd' op' a b =>
     decide (rd' = rd ∧ rd ≠ .x0 ∧ op' = op ∧ mark (pc + 4) = j) && mSrcEq a x && mSrcEq b y
   | _=>false
 | .branch op a b yes no =>
   match m with
   | .branch op' a' b' off =>
     decide (op' = op ∧ a' = a ∧ b' = b ∧ mark (pc + off) = yes ∧ mark (pc + 4) = no)
   | _=>false
 | .load k rd rs off j =>
   match m with
   | .load k' rd' rs' off' =>
     decide (k' = k ∧ rd' = rd ∧ rd ≠ .x0 ∧ rs' = rs ∧ off' = off ∧ mark (pc + 4) = j)
   | _=>false
 | .store k rs1 rs2 off j =>
   match m with
   | .store k' rs1' rs2' off' =>
     decide (k' = k ∧ rs1' = rs1 ∧ rs2' = rs2 ∧ off' = off ∧ mark (pc + 4) = j)
   | _=>false
def MRule.holds (s t : MachineState) (next : T) : MRule T→ Prop
 | .pass live storeOk ecallOk dest =>
   next ∈ dest ∧
   (∀ r ∈ live,t.getReg r=s.getReg r) ∧
   ((∀ a,t.getMem a=s.getMem a) ∨
    (∃ k rs1 rs2 off,storeOk k rs1 off=true ∧
      accessValid (s.getReg rs1 + off) k.width=true ∧
      t=(k.write s (s.getReg rs1 + off) (s.getReg rs2)).setPC (s.pc + 4)) ∨
    (ecallOk=true ∧ ∃ ans,t=writeHash s ans))
 | .alu rd op x y j =>
   next=j ∧
   (∀ r,t.getReg r=if rd=r then op.eval (x.eval s) (y.eval s) else s.getReg r) ∧
   (∀ a,t.getMem a=s.getMem a)
 | .branch op a b yes no =>
   next=(if op.eval (s.getReg a) (s.getReg b) then yes else no) ∧
   (∀ r,t.getReg r=s.getReg r) ∧
   (∀ a,t.getMem a=s.getMem a)
 | .load k rd rs off j =>
   next=j ∧
   accessValid (s.getReg rs + off) k.width=true ∧
   (∀ r,t.getReg r=if rd=r then k.read s (s.getReg rs + off) else s.getReg r) ∧
   (∀ a,t.getMem a=s.getMem a)
 | .store k rs1 rs2 off j =>
   next=j ∧
   accessValid (s.getReg rs1 + off) k.width=true ∧
   t=(k.write s (s.getReg rs1 + off) (s.getReg rs2)).setPC (s.pc + 4) ∧
   (∀ r,t.getReg r=s.getReg r)
theorem mem_preserved_nonstore (m : Micro) {s t : MachineState} (ho : m.exec s=some t)
    (hns : ∀ k rs1 rs2 off,m ≠ .store k rs1 rs2 off) :
    ∀ a,t.getMem a=s.getMem a:=by
  intro a
  cases m with
  | alu rd op x y =>
    simp only [Micro.exec,Option.some.injEq] at ho; subst ho
    rw [MachineState.getMem_setPC,MachineState.getMem_setReg]
  | load k rd rs off =>
    simp only [Micro.exec] at ho; split at ho
    · cases Option.some.inj ho; rw [MachineState.getMem_setPC,MachineState.getMem_setReg]
    · contradiction
  | store k rs1 rs2 off=>exact absurd rfl (hns k rs1 rs2 off)
  | branch op a' b' off =>
    simp only [Micro.exec,Option.some.injEq] at ho; subst ho; rw [MachineState.getMem_setPC]
  | jal rd off =>
    simp only [Micro.exec,Option.some.injEq] at ho; subst ho
    rw [MachineState.getMem_setPC,MachineState.getMem_setReg]
  | jalr rd rs off =>
    simp only [Micro.exec,Option.some.injEq] at ho; subst ho
    rw [MachineState.getMem_setPC,MachineState.getMem_setReg]
theorem MRule.sound {s t : MachineState} {i : Instruction} {m : Micro}
    {mark : Word→ T} {rule : MRule T}
    (ho : ordinaryStep s i=some t) (hc : classify i=some m)
    (hv : rule.valid mark s.pc i m=true) : rule.holds s t (mark t.pc):=by
  have hm:=ho
  rw [classify_sound hc] at hm
  cases rule with
  | pass live storeOk ecallOk dest =>
    simp only [MRule.valid,Bool.and_eq_true] at hv
    obtain ⟨⟨keep,sok⟩,targets⟩:=hv
    refine ⟨?_,?_,?_⟩
    · split at targets
      next xs hs=>exact of_decide_eq_true (List.all_eq_true.mp targets t.pc (A156.Control.succs_sound ho hs))
      contradiction
    · intro r hr
      apply A156.Clock.preserved m hm r
      intro he; rw [he] at keep; exact (of_decide_eq_true keep) hr
    · cases m with
      | store k rs1 rs2 off =>
        right; left
        simp only [Micro.exec] at hm
        split at hm
        next hval =>
          cases Option.some.inj hm
          exact ⟨k,rs1,rs2,off,sok,hval,rfl⟩
        contradiction
      | alu _ _ _ _ | load _ _ _ _ | branch _ _ _ _ | jal _ _ | jalr _ _ _ =>
        left
        exact mem_preserved_nonstore _ hm (by intro _ _ _ _ h; cases h)
  | alu rd op x y j =>
    cases m <;> simp only [MRule.valid,Bool.and_eq_true,decide_eq_true_eq] at hv <;> try contradiction
    obtain ⟨⟨⟨rfl,hn,rfl,hj⟩,hx⟩,hy⟩:=hv
    cases mSrc_eq hx; cases mSrc_eq hy
    simp only [Micro.exec,Option.some.injEq] at hm; subst hm
    refine ⟨hj,fun r => ?_,fun a=>by rw [MachineState.getMem_setPC,MachineState.getMem_setReg]⟩
    rw [MachineState.getReg_setPC]
    split
    · next he=>subst r; exact MachineState.getReg_setReg_eq hn
    · next he=>exact MachineState.getReg_setReg_ne _ _ _ _ he
  | branch op a b yes no =>
    cases m <;> simp only [MRule.valid,decide_eq_true_eq] at hv <;> try contradiction
    obtain ⟨rfl,rfl,rfl,hy,hn⟩:=hv
    simp only [Micro.exec,Option.some.injEq] at hm; subst hm
    refine ⟨?_,fun _=>rfl,fun a=>MachineState.getMem_setPC⟩
    rw [show ∀ (u : MachineState) (p : Word),(u.setPC p).pc=p from fun _ _=>rfl]
    split
    · exact hy
    · exact hn
  | load k rd rs off j =>
    cases m <;> simp only [MRule.valid,decide_eq_true_eq] at hv <;> try contradiction
    obtain ⟨rfl,rfl,hn,rfl,rfl,hj⟩:=hv
    simp only [Micro.exec] at hm
    split at hm
    next hval =>
      cases Option.some.inj hm
      refine ⟨hj,hval,fun r => ?_,fun a=>by rw [MachineState.getMem_setPC,MachineState.getMem_setReg]⟩
      rw [MachineState.getReg_setPC]
      split
      · next he=>subst r; exact MachineState.getReg_setReg_eq hn
      · next he=>exact MachineState.getReg_setReg_ne _ _ _ _ he
    contradiction
  | store k rs1 rs2 off j =>
    cases m <;> simp only [MRule.valid,decide_eq_true_eq] at hv <;> try contradiction
    obtain ⟨rfl,rfl,rfl,rfl,hj⟩:=hv
    simp only [Micro.exec] at hm
    split at hm
    next hval =>
      cases Option.some.inj hm
      refine ⟨hj,hval,rfl,fun r => ?_⟩
      cases ‹StoreKind› <;> rfl
    contradiction
def MPlan.check (p : MPlan T) (pc : Word) (i : Instruction) : Bool :=
 let r:=p.rule (p.mark pc)
 match i with
 | .base .ECALL =>
  match r with
  | .pass _ _ ecallOk dest=>pc == 4108 || (ecallOk && decide (p.mark (pc + 4) ∈ dest))
  | _=>false
 | _ =>
  match classify i with
  | none=>false
  | some m=>r.valid p.mark pc i m
def MPlan.scan (p : MPlan T) : Nat→ List (BitVec 32)→ Bool
 | _,[]=>true
 | a,w :: ws =>
   (match decodeInstruction w with
     | none=>false
     | some i=>p.check (BitVec.ofNat 64 a) i) && p.scan (a + 4) ws
theorem MPlan.at_index (p : MPlan T) {ws : List (BitVec 32)} {a n : Nat}
    {w : BitVec 32} {i : Instruction}
    (h : p.scan a ws=true) (he : ws[n]? = some w) (hw : decodeInstruction w=some i) :
    p.check (BitVec.ofNat 64 (a + 4 * n)) i=true:=by
  induction ws generalizing a n with
  | nil=>simp at he
  | cons u us ih =>
    simp only [MPlan.scan,Bool.and_eq_true] at h
    cases n with
    | zero=>simp at he; subst u; simpa [hw] using h.1
    | succ n =>
      have h' := ih h.2 (show us[n]? = some w from he)
      rwa [show a + 4 * (n + 1)=a + 4 + 4 * n by omega]
theorem MPlan.fetched (p : MPlan T) {im : Image} {s : MachineState} {i : Instruction}
    (hc : p.scan 4096 im.code=true) (hf : fetch im s=some i) :
    p.check s.pc i=true:=by
  unfold fetch at hf
  split at hf
  · next ha =>
      cases he : im.code[(s.pc.toNat - 0x1000) / 4]? with
      | none=>rw [he] at hf; contradiction
      | some w =>
        rw [he] at hf
        change decodeInstruction w=some i at hf
        have ho:=p.at_index hc he hf
        rw [show 4096 + 4 * ((s.pc.toNat - 0x1000) / 4) = s.pc.toNat by omega,
          BitVec.ofNat_toNat] at ho
        simpa using ho
  · contradiction
theorem MPlan.ordinary (p : MPlan T) {s t : MachineState} {i : Instruction}
    (hc : p.check s.pc i=true) (ho : ordinaryStep s i=some t) :
    (p.rule (p.mark s.pc)).holds s t (p.mark t.pc):=by
  simp only [MPlan.check] at hc
  split at hc
  · contradiction
  split at hc
  · contradiction
  next m he=>exact MRule.sound ho he hc
theorem MPlan.hashed (p : MPlan T) {s : MachineState}
    (hc : p.check s.pc (.base .ECALL)=true) (hr : Ready s)
    (hz : s.getReg .x5=0) (ans : BitVec 256) :
    (p.rule (p.mark s.pc)).holds s (writeHash s ans) (p.mark (writeHash s ans).pc):=by
  simp only [MPlan.check] at hc
  split at hc
  next live storeOk ecallOk dest he =>
    rw [he]
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    rcases hc with h4108 | ⟨heok,hdest⟩
    · have h1:=hr h4108; rw [hz] at h1; contradiction
    · refine ⟨hdest,fun _ _=>rfl,Or.inr (Or.inr ⟨heok,ans,rfl⟩)⟩
  contradiction
theorem reach_mplan_inv {T : Type} [DecidableEq T] (p : MPlan T)
    (valid : p.scan 4096 verifyImage.code=true)
    (inv : T→ MachineState→ Nat→ Prop)
    {h : Hash} {im : Image} {start : MachineState}
    (code : im.code=verifyImage.code) (pc0 : start.pc=4096)
    (h0 : inv (p.mark start.pc) start 0)
    (hstep : ∀ s t layer,
      Reach h im start s layer→
      inv (p.mark s.pc) s layer→
      (p.rule (p.mark s.pc)).holds s t (p.mark t.pc)→
      inv (p.mark t.pc) t (follow layer s)) :
    ∀ {s layer},Reach h im start s layer→ inv (p.mark s.pc) s layer:=by
  have hc : p.scan 4096 im.code=true:=code.symm ▸ valid
  intro s layer hr
  induction hr with
  | init=>exact h0
  | ordinary prev read ok ih =>
    have ha:=p.fetched hc read
    exact hstep _ _ _ prev ih (p.ordinary ha ok)
  | hash prev read zero _ ih =>
    have ha:=p.fetched hc read
    have hready:=reach_ready code pc0 prev
    exact hstep _ _ _ prev ih (p.hashed ha hready zero _)
end A156.EntryReads
end
section
namespace A156.EntryReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter A156.Yukon
open A156.Clock A156.Clock.Ratio A156.Clock.Local A156.Clock.Local.Data
open ShrincsGolfCandidate.M167_2832.Machine.Rv
namespace A3
inductive Tag | out | s1 | s2 | s3 | live
 deriving DecidableEq,Repr
def mark (p : Word) : Tag :=
 let a:=p.toNat
 if a=0x14d4 then .s1
 else if a=0x14d8 then .s2
 else if a=0x14dc then .s3
 else if 0x14e0 ≤ a∧a ≤ 0x33d8  ∨ 0x3b0c ≤ a ∧ a < 0x4000 then .live
 else .out
def rule : Tag→ Rule Tag
 | .out => .pass [] [.out,.s1]
 | .s1 => .alu .x13 .add (.imm (luiVal (BitVec.ofNat 20 1))) (.imm 0) .s2
 | .s2 => .alu .x13 (.w .add) (.reg .x13) (.imm (signExtend12 (BitVec.ofNat 12 0x110))) .s3
 | .s3 => .alu .x13 .add (.reg .x2) (.reg .x13) .live
 | .live => .pass [.x13] [.live,.out]
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
def inv : Tag→ MachineState→ Nat→ Prop
 | .out,_,_=>True
 | .s1,_,_=>True
 | .s2,s,_=>s.getReg .x13=word 0x1000
 | .s3,s,_=>s.getReg .x13=word 0x1110∧s.pc=word 0x14dc
 | .live,s,_=>s.getReg .x13=word 0xfee500
theorem holds (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736)
   (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer) :
   inv (mark s.pc) s layer:=by
 have pc0 : (Data.start key sign m pk sig).pc=4096 :=
   entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
 refine reach_plan_inv plan checked inv rfl pc0 (by rw [pc0]; trivial) ?_ hr
 intro u t _ hru hu act
 dsimp only [plan] at hu act ⊢
 cases hq : mark u.pc <;>
   simp only [rule,hq,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act hu
 case out =>
   rcases act.1 with hm | hm <;> (rw [hm]; trivial)
 case s1 =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x13,if_pos rfl,Src.eval,Src.eval]; decide
 case s2 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_⟩
   · rw [act.2 .x13,if_pos rfl,Src.eval,Src.eval,hu]; decide
   · have hmt : mark t.pc = .s3:=act.1
     unfold mark at hmt; dsimp only at hmt
     split at hmt
     · cases hmt
     · split at hmt
       · cases hmt
       · split at hmt
         · next he=>exact BitVec.eq_of_toNat_eq he
         · split at hmt <;> cases hmt
 case s3 =>
   rw [act.1]; dsimp only [inv]
   have hsp : u.getReg .x2=word 0xfed3f0:=sp_main key sign m pk sig h hru (by rw [hu.2]; decide)
   rw [act.2 .x13,if_pos rfl,Src.eval,Src.eval,hsp,hu.1]; decide
 case live =>
   rcases act.1 with hm | hm
   · rw [hm]; exact (act.2 .x13 (by simp)).trans hu
   · rw [hm]; trivial
end A3
theorem a3_main (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hm : 0x14e0 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x33d8) :
  s.getReg .x13=word 0xfee500:=by
 have hi:=A3.holds key sign m pk sig h hr
 unfold A3.mark at hi
 have h1 : s.pc.toNat ≠ 0x14d4:=by omega
 have h2 : s.pc.toNat ≠ 0x14d8:=by omega
 have h3 : s.pc.toNat ≠ 0x14dc:=by omega
 simp only [h1,h2,h3,hm,and_self,↓reduceIte] at hi
 exact hi
end A156.EntryReads
end
section
namespace A156.EntryReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter A156.Yukon
open A156.Clock A156.Clock.Ratio A156.Clock.Local A156.Clock.Local.Data
open ShrincsGolfCandidate.M167_2832.Machine.Rv
namespace OwnerSite
inductive Tag
 | out
 | initT2 | pre
 | f1 | f2 | f3 | f4 | f5 | f6 | swOwner
 | mid1
 | lpA7 | lpMid | lpT3 | lpBody | lpIncT2 | lpStore | lpIncA7 | lpIncA5 | lpBr
 | mid2
 | ec1 | ec2 | ec3 | ecPost
 | ldOwner | preDec | dec1 | shl32 | shr32 | preTest | postTest
 deriving DecidableEq,Repr
private def isEc1 (a : Nat) : Bool :=
 a == 0x1c6c || a == 0x1ecc || a == 0x1fa8 ||
 a == 0x2084 || a == 0x2194 || a == 0x225c || a == 0x233c || a == 0x23e8 || a == 0x25a4
private def isEc2 (a : Nat) : Bool :=
 a == 0x1c70 || a == 0x1ed0 || a == 0x1fac ||
 a == 0x2088 || a == 0x2198 || a == 0x2260 || a == 0x2340 || a == 0x23ec || a == 0x25a8
private def isEc3 (a : Nat) : Bool :=
 a == 0x1c74 || a == 0x1ed4 || a == 0x1fb0 ||
 a == 0x208c || a == 0x219c || a == 0x2264 || a == 0x2344 || a == 0x23f0 || a == 0x25ac
private def isEcPost (a : Nat) : Bool :=
 a == 0x1c78 ||
 a == 0x1ed8 || a == 0x1edc || a == 0x1fb4 || a == 0x1fb8 ||
 a == 0x2090 || a == 0x2094 || a == 0x21a0 || a == 0x21a4 ||
 a == 0x2268 || a == 0x226c || a == 0x2348 || a == 0x234c ||
 a == 0x23f4 || a == 0x23f8 || a == 0x25b0 || a == 0x25b4
private def markPre (a : Nat) : Tag :=
 bif a == 0x14d0 then .initT2
 else bif a == 0x14f0 then .f1
 else bif a == 0x14f4 then .f2
 else bif a == 0x14f8 then .f3
 else bif a == 0x14fc then .f4
 else bif a == 0x1500 then .f5
 else bif a == 0x1504 then .f6
 else bif a == 0x1508 then .swOwner
 else .pre
private def markLp (a : Nat) : Tag :=
 bif a == 0x1628 then .lpA7
 else bif a == 0x1638 then .lpT3
 else bif a == 0x166c then .lpIncT2
 else bif a == 0x1670 then .lpStore
 else bif a == 0x1674 then .lpIncA7
 else bif a == 0x1678 then .lpIncA5
 else bif a == 0x167c then .lpBr
 else bif a < 0x1638 then .lpMid
 else .lpBody
private def markMid2 (a : Nat) : Tag :=
 bif a < 0x1c6c then .mid2
 else bif isEc1 a then .ec1
 else bif isEc2 a then .ec2
 else bif isEc3 a then .ec3
 else bif isEcPost a then .ecPost
 else .mid2
private def markTail (a : Nat) : Tag :=
 bif a == 0x25e4 then .ldOwner
 else bif a == 0x25f4 then .dec1
 else bif a == 0x25f8 then .shl32
 else bif a == 0x25fc then .shr32
 else bif a < 0x25f4 then .preDec
 else bif a ≤ 0x260c then .preTest
 else .postTest
def mark (p : Word) : Tag :=
 let a:=p.toNat
 bif (a < 0x14d0 || 0x26b8 < a) then .out
 else bif (0x1680 ≤ a && a ≤ 0x25e0) then markMid2 a
 else bif (0x150c ≤ a && a ≤ 0x1624) then .mid1
 else bif a ≤ 0x1508 then markPre a
 else bif a ≤ 0x167c then markLp a
 else markTail a
def safeStore (k : StoreKind) (rs1 : Reg) (off : Word) : Bool :=
 (rs1 == .x2 &&
   ((k == .w && off == word 0xd8) ||
    (off.toNat < 0xd8 || (0xe0 ≤ off.toNat && off.toNat < 0x200)))) ||
 (rs1 == .x13 && (0x98 ≤ off.toNat && off.toNat ≤ 0xd0))
def noStore (_ : StoreKind) (_ : Reg) (_ : Word) : Bool:=false
def allStore (_ : StoreKind) (_ : Reg) (_ : Word) : Bool:=true
def rule : Tag→ MRule Tag
 | .out => .pass [] allStore true [.out,.initT2]
 | .initT2 => .alu .x7 .add (.reg .x0) (.imm 0) .pre
 | .pre => .pass [.x7] noStore false [.pre,.f1]
 | .f1 => .alu .x12 .sltu (.reg .x6) (.imm (signExtend12 (BitVec.ofNat 12 0x3c0))) .f2
 | .f2 => .alu .x8 .xor (.reg .x12) (.imm 1) .f3
 | .f3 => .alu .x12 .sltu (.reg .x30) (.imm (signExtend12 (BitVec.ofNat 12 0x138))) .f4
 | .f4 => .alu .x9 .xor (.reg .x12) (.imm 1) .f5
 | .f5 => .alu .x12 .add (.reg .x9) (.reg .x8) .f6
 | .f6 => .alu .x12 .add (.reg .x12) (.imm 4) .swOwner
 | .swOwner => .store .w .x2 .x12 (word 0xdc) .mid1
 | .mid1 => .pass [.x7] safeStore false [.mid1,.lpA7]
 | .lpA7 => .alu .x17 .add (.reg .x2) (.imm (signExtend12 (BitVec.ofNat 12 0x148))) .lpMid
 | .lpMid => .pass [.x7,.x17] noStore false [.lpMid,.lpT3]
 | .lpT3 => .alu .x28 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 0x26))) .lpBody
 | .lpBody => .pass [.x7,.x17,.x28] noStore false [.lpBody,.lpIncT2]
 | .lpIncT2 => .alu .x7 .add (.reg .x7) (.imm 1) .lpStore
 | .lpStore => .store .h .x17 .x30 0 .lpIncA7
 | .lpIncA7 => .alu .x17 .add (.reg .x17) (.imm 2) .lpIncA5
 | .lpIncA5 => .pass [.x7,.x17,.x28] noStore false [.lpBr]
 | .lpBr => .branch .ne .x7 .x28 .lpBody .mid2
 | .mid2 => .pass [] safeStore false [.mid2,.ec1,.ldOwner,.postTest,.out]
 | .ec1 => .alu .x12 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 0x11))) .ec2
 | .ec2 => .alu .x12 .sll (.reg .x12) (.imm 8) .ec3
 | .ec3 => .alu .x12 .add (.reg .x2) (.reg .x12) .ecPost
 | .ecPost => .pass [.x12] noStore true [.ecPost,.mid2]
 | .ldOwner => .load .w .x15 .x2 (word 0xdc) .preDec
 | .preDec => .pass [.x15] noStore false [.preDec,.dec1]
 | .dec1 => .alu .x15 .add (.reg .x15) (.imm (signExtend12 (BitVec.ofNat 12 (4096 - 1)))) .shl32
 | .shl32 => .alu .x15 .sll (.reg .x15) (.imm 0x20) .shr32
 | .shr32 => .alu .x15 .srl (.reg .x15) (.imm 0x20) .preTest
 | .preTest => .pass [.x15] noStore false [.preTest,.postTest,.mid2,.out]
 | .postTest => .pass [] noStore false [.postTest,.mid2,.out]
def plan : MPlan Tag:=⟨mark,rule⟩
theorem checked : plan.scan 4096 verifyImage.code=true:=by decide +kernel
def ownerSlotOk (s : MachineState) : Prop :=
 let v:=(s.getWord32 (word 0xfed4cc)).toNat
 4 ≤ v∧v ≤ 6
private theorem safeStore_preserves_owner (key sign : Image) (m : ShrincsGolf.Message)
   (pk : PublicKey) (sig : Bytes 2736) (h : Hash) {u t : MachineState} {layer : Nat}
   (hru : Reach h verifyImage (Data.start key sign m pk sig) u layer)
   (hpc : 0x150c ≤ u.pc.toNat∧u.pc.toNat ≤ 0x26b8)
   (hok : ownerSlotOk u)
   (hmem : (∀ a,t.getMem a=u.getMem a) ∨
     (∃ k rs1 rs2 off,safeStore k rs1 off=true ∧
       accessValid (u.getReg rs1 + off) k.width=true ∧
       t=(k.write u (u.getReg rs1 + off) (u.getReg rs2)).setPC (u.pc + 4))) :
   ownerSlotOk t:=by
 rcases hmem with hsame | ⟨k,rs1,rs2,off,hsok,hval,rfl⟩
 · unfold ownerSlotOk MachineState.getWord32; rw [hsame]; exact hok
 · unfold ownerSlotOk
   rw [getWord32_setPC]
   simp only [safeStore,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hsok
   rcases hsok with ⟨rfl,hsp_case⟩ | ⟨rfl,hlo,hhi⟩
   · have hsp : u.getReg .x2 = word 0xfed3f0 := sp_main key sign m pk sig h hru (by omega)
     rcases hsp_case with ⟨rfl,rfl⟩ | hoff
     · rw [hsp]
       have haddr : word 0xfed3f0 + word 0xd8=word 0xfed4c8:=by decide
       rw [haddr]
       rw [getWord32_store_w_other u (word 0xfed4c8) _ (word 0xfed4cc) (by decide) (by decide)]
       exact hok
     · unfold MachineState.getWord32
       have haddr_nat : (u.getReg .x2 + off).toNat=0xfed3f0 + off.toNat:=by
         rw [hsp,word,BitVec.toNat_add,BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (by decide : 0xfed3f0 < 2 ^ 64),
           Nat.mod_eq_of_lt (by rcases hoff with h1 | ⟨_,h2⟩ <;> omega)]
       rw [store_getMem_outside u k (u.getReg .x2 + off) _ (alignToDword (word 0xfed4cc)) hval
         (by decide) (by
           change (u.getReg .x2 + off).toNat < 0xfed4c8∨0xfed4c8 + 8 ≤ (u.getReg .x2 + off).toNat
           rw [haddr_nat]; rcases hoff with h1 | ⟨h1,_⟩ <;> omega)]
       exact hok
   · have ha3 : u.getReg .x13 = word 0xfee500 := a3_main key sign m pk sig h hru (by omega)
     unfold MachineState.getWord32
     have haddr_nat : (u.getReg .x13 + off).toNat=0xfee500 + off.toNat:=by
       rw [ha3,word,BitVec.toNat_add,BitVec.toNat_ofNat,
         Nat.mod_eq_of_lt (by decide : 0xfee500 < 2 ^ 64),
         Nat.mod_eq_of_lt (by omega)]
     rw [store_getMem_outside u k (u.getReg .x13 + off) _ (alignToDword (word 0xfed4cc)) hval
       (by decide) (by
         change (u.getReg .x13 + off).toNat < 0xfed4c8∨0xfed4c8 + 8 ≤ (u.getReg .x13 + off).toNat
         rw [haddr_nat]; omega)]
     exact hok
def inv : Tag→ MachineState→ Nat→ Prop
 | .out,_,_=>True
 | .initT2,_,_=>True
 | .pre,s,_=>s.getReg .x7=0
 | .f1,s,_=>s.getReg .x7=0
 | .f2,s,_=>s.getReg .x7=0∧(s.getReg .x12=0∨s.getReg .x12=1)
 | .f3,s,_=>s.getReg .x7=0∧(s.getReg .x8=0∨s.getReg .x8=1)
 | .f4,s,_=>s.getReg .x7=0∧(s.getReg .x8=0∨s.getReg .x8=1) ∧
                      (s.getReg .x12=0∨s.getReg .x12=1)
 | .f5,s,_=>s.getReg .x7=0∧(s.getReg .x8=0∨s.getReg .x8=1) ∧
                      (s.getReg .x9=0∨s.getReg .x9=1)
 | .f6,s,_=>s.getReg .x7=0∧(s.getReg .x12=0∨s.getReg .x12=1∨s.getReg .x12=2)
 | .swOwner,s,_=>s.getReg .x7=0∧(s.getReg .x12=4∨s.getReg .x12=5∨s.getReg .x12=6) ∧
                      s.pc=word 0x1508
 | .mid1,s,_=>s.getReg .x7=0∧ownerSlotOk s∧0x150c ≤ s.pc.toNat∧s.pc.toNat ≤ 0x1624
 | .lpA7,s,_=>s.getReg .x7=0∧ownerSlotOk s∧s.pc=word 0x1628
 | .lpMid,s,_=>s.getReg .x7=0∧s.getReg .x17=word 0xfed538∧ownerSlotOk s
 | .lpT3,s,_=>s.getReg .x7=0∧s.getReg .x17=word 0xfed538∧ownerSlotOk s
 | .lpBody,s,_ => ∃ k : Nat,k < 38∧s.getReg .x7=word k ∧
                      s.getReg .x17=word (0xfed538 + 2 * k)∧s.getReg .x28=word 38∧ownerSlotOk s
 | .lpIncT2,s,_ => ∃ k : Nat,k < 38∧s.getReg .x7=word k ∧
                      s.getReg .x17=word (0xfed538 + 2 * k)∧s.getReg .x28=word 38∧ownerSlotOk s
 | .lpStore,s,_ => ∃ k : Nat,k < 38∧s.getReg .x7=word (k + 1) ∧
                      s.getReg .x17=word (0xfed538 + 2 * k)∧s.getReg .x28=word 38∧ownerSlotOk s
 | .lpIncA7,s,_ => ∃ k : Nat,k < 38∧s.getReg .x7=word (k + 1) ∧
                      s.getReg .x17=word (0xfed538 + 2 * k)∧s.getReg .x28=word 38∧ownerSlotOk s
 | .lpIncA5,s,_ => ∃ k : Nat,k < 38∧s.getReg .x7=word (k + 1) ∧
                      s.getReg .x17=word (0xfed538 + 2 * (k + 1))∧s.getReg .x28=word 38∧ownerSlotOk s
 | .lpBr,s,_ => ∃ k : Nat,k < 38∧s.getReg .x7=word (k + 1) ∧
                      s.getReg .x17=word (0xfed538 + 2 * (k + 1))∧s.getReg .x28=word 38∧ownerSlotOk s
 | .mid2,s,_=>ownerSlotOk s∧0x1680 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x25e0
 | .ec1,s,_=>ownerSlotOk s
 | .ec2,s,_=>ownerSlotOk s∧s.getReg .x12=word 0x11
 | .ec3,s,_=>ownerSlotOk s∧s.getReg .x12=word 0x1100∧0x1680 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x25e0
 | .ecPost,s,_=>ownerSlotOk s∧s.getReg .x12=word 0xfee4f0
 | .ldOwner,s,_=>ownerSlotOk s∧s.pc=word 0x25e4
 | .preDec,s,_=>ownerSlotOk s∧(s.getReg .x15=4∨s.getReg .x15=5∨s.getReg .x15=6)
 | .dec1,s,_=>ownerSlotOk s∧(s.getReg .x15=4∨s.getReg .x15=5∨s.getReg .x15=6)
 | .shl32,s,_=>ownerSlotOk s∧(s.getReg .x15=3∨s.getReg .x15=4∨s.getReg .x15=5)
 | .shr32,s,_=>ownerSlotOk s ∧
                      (s.getReg .x15=(3#64 <<< 32)∨s.getReg .x15=(4#64 <<< 32)∨s.getReg .x15=(5#64 <<< 32))
 | .preTest,s,_=>ownerSlotOk s∧(s.getReg .x15=3∨s.getReg .x15=4∨s.getReg .x15=5)
 | .postTest,s,_=>ownerSlotOk s
private theorem markPre_ne (a : Nat) :
  markPre a ≠ .mid1∧markPre a ≠ .mid2∧markPre a ≠ .ec3∧markPre a ≠ .lpA7∧markPre a ≠ .ldOwner:=by
 unfold markPre
 cases a == 0x14d0 <;> cases a == 0x14f0 <;> cases a == 0x14f4 <;> cases a == 0x14f8 <;>
  cases a == 0x14fc <;> cases a == 0x1500 <;> cases a == 0x1504 <;> cases a == 0x1508 <;> decide
private theorem markPre_eq_swOwner {a : Nat} (h : markPre a = .swOwner) : a=0x1508:=by
  unfold markPre at h
  by_cases h8 : (a == 0x1508)=true
  · exact beq_iff_eq.mp h8
  · exfalso
    have hf : (a == 0x1508)=false:=Bool.eq_false_iff.mpr h8
    rw [hf] at h
    cases h1 : (a == 0x14d0) <;> rw [h1] at h
    · cases h2 : (a == 0x14f0) <;> rw [h2] at h
      · cases h3 : (a == 0x14f4) <;> rw [h3] at h
        · cases h4 : (a == 0x14f8) <;> rw [h4] at h
          · cases h5 : (a == 0x14fc) <;> rw [h5] at h
            · cases h6 : (a == 0x1500) <;> rw [h6] at h
              · cases h7 : (a == 0x1504) <;> rw [h7] at h <;> cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
private theorem markLp_ne (a : Nat) :
  markLp a ≠ .mid1∧markLp a ≠ .mid2∧markLp a ≠ .ec3∧markLp a ≠ .swOwner∧markLp a ≠ .ldOwner:=by
 unfold markLp
 cases a == 0x1628 <;> cases a == 0x1638 <;> cases a == 0x166c <;> cases a == 0x1670 <;>
  cases a == 0x1674 <;> cases a == 0x1678 <;> cases a == 0x167c <;> cases decide (a < 0x1638) <;> decide
private theorem markLp_eq_lpA7 {a : Nat} (h : markLp a = .lpA7) : a=0x1628:=by
  unfold markLp at h
  by_cases h0 : (a == 0x1628)=true
  · exact beq_iff_eq.mp h0
  · exfalso
    have hf : (a == 0x1628)=false:=Bool.eq_false_iff.mpr h0
    rw [hf] at h
    cases h1 : (a == 0x1638) <;> rw [h1] at h
    · cases h2 : (a == 0x166c) <;> rw [h2] at h
      · cases h3 : (a == 0x1670) <;> rw [h3] at h
        · cases h4 : (a == 0x1674) <;> rw [h4] at h
          · cases h5 : (a == 0x1678) <;> rw [h5] at h
            · cases h6 : (a == 0x167c) <;> rw [h6] at h
              · cases h7 : decide (a < 0x1638) <;> rw [h7] at h <;> cases h
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
private theorem markMid2_ne (a : Nat) :
  markMid2 a ≠ .mid1∧markMid2 a ≠ .swOwner∧markMid2 a ≠ .lpA7∧markMid2 a ≠ .ldOwner:=by
 unfold markMid2
 cases decide (a < 0x1c6c) <;> cases isEc1 a <;> cases isEc2 a <;> cases isEc3 a <;> cases isEcPost a <;> decide
private theorem markTail_ne (a : Nat) :
  markTail a ≠ .mid1∧markTail a ≠ .mid2∧markTail a ≠ .ec3∧markTail a ≠ .swOwner∧markTail a ≠ .lpA7:=by
 unfold markTail
 cases a == 0x25e4 <;> cases a == 0x25f4 <;> cases a == 0x25f8 <;> cases a == 0x25fc <;>
  cases decide (a < 0x25f4) <;> cases decide (a ≤ 0x260c) <;> decide
private theorem markTail_eq_ldOwner {a : Nat} (h : markTail a = .ldOwner) : a=0x25e4:=by
  unfold markTail at h
  by_cases h0 : (a == 0x25e4)=true
  · exact beq_iff_eq.mp h0
  · exfalso
    have hf : (a == 0x25e4)=false:=Bool.eq_false_iff.mpr h0
    rw [hf] at h
    cases h1 : (a == 0x25f4) <;> rw [h1] at h
    · cases h2 : (a == 0x25f8) <;> rw [h2] at h
      · cases h3 : (a == 0x25fc) <;> rw [h3] at h
        · cases h4 : decide (a < 0x25f4) <;> rw [h4] at h
          · cases h5 : decide (a ≤ 0x260c) <;> rw [h5] at h <;> cases h
          · cases h
        · cases h
      · cases h
    · cases h
private theorem mark_eq_swOwner {p : Word} (h : mark p = .swOwner) : p=word 0x1508:=by
  unfold mark at h; dsimp only at h
  cases h1 : decide (p.toNat < 0x14d0) || decide (0x26b8 < p.toNat) <;> rw [h1] at h
  · cases h2 : decide (0x1680 ≤ p.toNat) && decide (p.toNat ≤ 0x25e0) <;> rw [h2] at h
    · cases h3 : decide (0x150c ≤ p.toNat) && decide (p.toNat ≤ 0x1624) <;> rw [h3] at h
      · cases h4 : decide (p.toNat ≤ 0x1508) <;> rw [h4] at h
        · cases h5 : decide (p.toNat ≤ 0x167c) <;> rw [h5] at h
          · exact absurd h (markTail_ne _).2.2.2.1
          · exact absurd h (markLp_ne _).2.2.2.1
        · exact BitVec.eq_of_toNat_eq (markPre_eq_swOwner h)
      · cases h
    · exact absurd h (markMid2_ne _).2.1
  · cases h
private theorem mark_eq_lpA7 {p : Word} (h : mark p = .lpA7) : p=word 0x1628:=by
  unfold mark at h; dsimp only at h
  cases h1 : decide (p.toNat < 0x14d0) || decide (0x26b8 < p.toNat) <;> rw [h1] at h
  · cases h2 : decide (0x1680 ≤ p.toNat) && decide (p.toNat ≤ 0x25e0) <;> rw [h2] at h
    · cases h3 : decide (0x150c ≤ p.toNat) && decide (p.toNat ≤ 0x1624) <;> rw [h3] at h
      · cases h4 : decide (p.toNat ≤ 0x1508) <;> rw [h4] at h
        · cases h5 : decide (p.toNat ≤ 0x167c) <;> rw [h5] at h
          · exact absurd h (markTail_ne _).2.2.2.2
          · exact BitVec.eq_of_toNat_eq (markLp_eq_lpA7 h)
        · exact absurd h (markPre_ne _).2.2.2.1
      · cases h
    · exact absurd h (markMid2_ne _).2.2.1
  · cases h
private theorem mark_eq_ldOwner {p : Word} (h : mark p = .ldOwner) : p=word 0x25e4:=by
  unfold mark at h; dsimp only at h
  cases h1 : decide (p.toNat < 0x14d0) || decide (0x26b8 < p.toNat) <;> rw [h1] at h
  · cases h2 : decide (0x1680 ≤ p.toNat) && decide (p.toNat ≤ 0x25e0) <;> rw [h2] at h
    · cases h3 : decide (0x150c ≤ p.toNat) && decide (p.toNat ≤ 0x1624) <;> rw [h3] at h
      · cases h4 : decide (p.toNat ≤ 0x1508) <;> rw [h4] at h
        · cases h5 : decide (p.toNat ≤ 0x167c) <;> rw [h5] at h
          · exact BitVec.eq_of_toNat_eq (markTail_eq_ldOwner h)
          · exact absurd h (markLp_ne _).2.2.2.2
        · exact absurd h (markPre_ne _).2.2.2.2
      · cases h
    · exact absurd h (markMid2_ne _).2.2.2
  · cases h
private theorem mark_eq_mid1 {p : Word} (h : mark p = .mid1) : 0x150c ≤ p.toNat∧p.toNat ≤ 0x1624:=by
  unfold mark at h; dsimp only at h
  cases h1 : decide (p.toNat < 0x14d0) || decide (0x26b8 < p.toNat) <;> rw [h1] at h
  · cases h2 : decide (0x1680 ≤ p.toNat) && decide (p.toNat ≤ 0x25e0) <;> rw [h2] at h
    · cases h3 : decide (0x150c ≤ p.toNat) && decide (p.toNat ≤ 0x1624) <;> rw [h3] at h
      · cases h4 : decide (p.toNat ≤ 0x1508) <;> rw [h4] at h
        · cases h5 : decide (p.toNat ≤ 0x167c) <;> rw [h5] at h
          · exact absurd h (markTail_ne _).1
          · exact absurd h (markLp_ne _).1
        · exact absurd h (markPre_ne _).1
      · simp only [Bool.and_eq_true,decide_eq_true_eq] at h3; exact h3
    · exact absurd h (markMid2_ne _).1
  · cases h
private theorem mark_eq_mid2 {p : Word} (h : mark p = .mid2) : 0x1680 ≤ p.toNat∧p.toNat ≤ 0x25e0:=by
  unfold mark at h; dsimp only at h
  cases h1 : decide (p.toNat < 0x14d0) || decide (0x26b8 < p.toNat) <;> rw [h1] at h
  · cases h2 : decide (0x1680 ≤ p.toNat) && decide (p.toNat ≤ 0x25e0) <;> rw [h2] at h
    · cases h3 : decide (0x150c ≤ p.toNat) && decide (p.toNat ≤ 0x1624) <;> rw [h3] at h
      · cases h4 : decide (p.toNat ≤ 0x1508) <;> rw [h4] at h
        · cases h5 : decide (p.toNat ≤ 0x167c) <;> rw [h5] at h
          · exact absurd h (markTail_ne _).2.1
          · exact absurd h (markLp_ne _).2.1
        · exact absurd h (markPre_ne _).2.1
      · cases h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h2; exact h2
  · cases h
private theorem mark_eq_ec3 {p : Word} (h : mark p = .ec3) : 0x1680 ≤ p.toNat∧p.toNat ≤ 0x25e0:=by
  unfold mark at h; dsimp only at h
  cases h1 : decide (p.toNat < 0x14d0) || decide (0x26b8 < p.toNat) <;> rw [h1] at h
  · cases h2 : decide (0x1680 ≤ p.toNat) && decide (p.toNat ≤ 0x25e0) <;> rw [h2] at h
    · cases h3 : decide (0x150c ≤ p.toNat) && decide (p.toNat ≤ 0x1624) <;> rw [h3] at h
      · cases h4 : decide (p.toNat ≤ 0x1508) <;> rw [h4] at h
        · cases h5 : decide (p.toNat ≤ 0x167c) <;> rw [h5] at h
          · exact absurd h (markTail_ne _).2.2.1
          · exact absurd h (markLp_ne _).2.2.1
        · exact absurd h (markPre_ne _).2.2.1
      · cases h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h2; exact h2
  · cases h
private theorem noStore_mem {s t : MachineState}
    (hmem : (∀ a,t.getMem a=s.getMem a) ∨
      (∃ k rs1 rs2 off,noStore k rs1 off=true ∧
        accessValid (s.getReg rs1 + off) k.width=true ∧
        t=(k.write s (s.getReg rs1 + off) (s.getReg rs2)).setPC (s.pc + 4)) ∨
      (false=true ∧ ∃ ans,t=writeHash s ans)) :
    ∀ a,t.getMem a=s.getMem a:=by
  rcases hmem with h | ⟨_,_,_,_,hs,_,_⟩ | ⟨he,_⟩
  · exact h
  · simp [noStore] at hs
  · cases he
private theorem ownerSlotOk_of_mem {s t : MachineState} (hok : ownerSlotOk s)
    (hmem : ∀ a,t.getMem a=s.getMem a) : ownerSlotOk t:=by
  unfold ownerSlotOk MachineState.getWord32; rw [hmem]; exact hok
theorem holds (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2736)
   (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer) :
   inv (mark s.pc) s layer:=by
 have pc0 : (Data.start key sign m pk sig).pc=4096 :=
   entry_pc (submitted (impl key sign verifyImage)) (m,pk,sig)
 refine reach_mplan_inv plan checked inv rfl pc0 (by rw [pc0]; trivial) ?_ hr
 intro u t _ hru hu act
 dsimp only [plan] at hu act ⊢
 cases hq : mark u.pc <;>
   simp only [rule,hq,MRule.holds,List.mem_cons,List.not_mem_nil,or_false] at act hu
 case out =>
   rcases act.1 with hm | hm <;> (rw [hm]; trivial)
 case initT2 =>
   rw [act.1]; dsimp only [inv]
   rw [act.2.1 .x7,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case pre =>
   rcases act.1 with hm | hm <;> (rw [hm]; exact (act.2.1 .x7 (by simp)).trans hu)
 case f1 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_⟩
   · rw [act.2.1 .x7,if_neg (by decide)]; exact hu
   · rw [act.2.1 .x12,if_pos rfl,BinOp.eval]; split <;> [exact Or.inr rfl; exact Or.inl rfl]
 case f2 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_⟩
   · rw [act.2.1 .x7,if_neg (by decide)]; exact hu.1
   · rw [act.2.1 .x8,if_pos rfl,Src.eval,Src.eval]
     rcases hu.2 with h0 | h1 <;> [rw [h0]; rw [h1]] <;> decide
 case f3 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_,?_⟩
   · rw [act.2.1 .x7,if_neg (by decide)]; exact hu.1
   · rw [act.2.1 .x8,if_neg (by decide)]; exact hu.2
   · rw [act.2.1 .x12,if_pos rfl,BinOp.eval]; split <;> [exact Or.inr rfl; exact Or.inl rfl]
 case f4 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_,?_⟩
   · rw [act.2.1 .x7,if_neg (by decide)]; exact hu.1
   · rw [act.2.1 .x8,if_neg (by decide)]; exact hu.2.1
   · rw [act.2.1 .x9,if_pos rfl,Src.eval,Src.eval]
     rcases hu.2.2 with h0 | h1 <;> [rw [h0]; rw [h1]] <;> decide
 case f5 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_⟩
   · rw [act.2.1 .x7,if_neg (by decide)]; exact hu.1
   · rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval]
     rcases hu.2.1 with h8 | h8 <;> rcases hu.2.2 with h9 | h9 <;>
       rw [h8,h9] <;> decide
 case f6 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_,mark_eq_swOwner act.1⟩
   · rw [act.2.1 .x7,if_neg (by decide)]; exact hu.1
   · rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval]
     rcases hu.2 with h0 | h1 | h2 <;> [rw [h0]; rw [h1]; rw [h2]] <;> decide
 case swOwner =>
   rw [act.1]; dsimp only [inv]
   obtain ⟨hm,_,ht,hreg⟩:=act
   have hsp : u.getReg .x2=word 0xfed3f0:=sp_main key sign m pk sig h hru (by rw [hu.2.2]; decide)
   have haddr : u.getReg .x2 + word 0xdc=word 0xfed4cc:=by rw [hsp]; decide
   refine ⟨(hreg .x7).trans hu.1,?_,mark_eq_mid1 hm⟩
   rw [ht]; unfold ownerSlotOk; rw [getWord32_setPC,haddr,getWord32_store_w_same u _ _ (by decide)]
   rcases hu.2.1 with h4 | h5 | h6 <;> [rw [h4]; rw [h5]; rw [h6]] <;> decide
 case mid1 =>
   obtain ⟨hm,hreg,hmem⟩:=act
   have hmem' : (∀ a, t.getMem a = u.getMem a) ∨
       (∃ k rs1 rs2 off,safeStore k rs1 off=true ∧
         accessValid (u.getReg rs1 + off) k.width=true ∧
         t=(k.write u (u.getReg rs1 + off) (u.getReg rs2)).setPC (u.pc + 4)):=by
     rcases hmem with h1 | h2 | ⟨hf,_⟩
     · exact Or.inl h1
     · exact Or.inr h2
     · cases hf
   have hok' := safeStore_preserves_owner key sign m pk sig h hru (by have := hu.2.2; omega) hu.2.1 hmem'
   rcases hm with hm | hm
   · rw [hm]; exact ⟨(hreg .x7 (by simp)).trans hu.1,hok',mark_eq_mid1 hm⟩
   · rw [hm]; exact ⟨(hreg .x7 (by simp)).trans hu.1,hok',mark_eq_lpA7 hm⟩
 case lpA7 =>
   rw [act.1]; dsimp only [inv]
   have hsp : u.getReg .x2=word 0xfed3f0:=sp_main key sign m pk sig h hru (by rw [hu.2.2]; decide)
   refine ⟨?_,?_,ownerSlotOk_of_mem hu.2.1 act.2.2⟩
   · rw [act.2.1 .x7,if_neg (by decide)]; exact hu.1
   · rw [act.2.1 .x17,if_pos rfl,Src.eval,Src.eval,hsp]; decide
 case lpMid =>
   have hmem:=noStore_mem act.2.2
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨(act.2.1 .x7 (by simp)).trans hu.1,
       (act.2.1 .x17 (by simp)).trans hu.2.1,ownerSlotOk_of_mem hu.2.2 hmem⟩)
 case lpT3 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨0,by decide,?_,?_,?_,ownerSlotOk_of_mem hu.2.2 act.2.2⟩
   · rw [act.2.1 .x7,if_neg (by decide)]; exact hu.1
   · rw [act.2.1 .x17,if_neg (by decide)]; exact hu.2.1
   · rw [act.2.1 .x28,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case lpBody =>
   obtain ⟨k,hk,h7,h17,h28,hok⟩:=hu
   have hmem:=noStore_mem act.2.2
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨k, hk, (act.2.1 .x7 (by simp)).trans h7,
       (act.2.1 .x17 (by simp)).trans h17,(act.2.1 .x28 (by simp)).trans h28,
       ownerSlotOk_of_mem hok hmem⟩)
 case lpIncT2 =>
   obtain ⟨k,hk,h7,h17,h28,hok⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨k,hk,?_,?_,?_,ownerSlotOk_of_mem hok act.2.2⟩
   · rw [act.2.1 .x7,if_pos rfl,Src.eval,Src.eval,h7]
     apply BitVec.eq_of_toNat_eq
     change (word k + 1#64).toNat=(word (k + 1)).toNat
     rw [word,word,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
     omega
   · rw [act.2.1 .x17,if_neg (by decide)]; exact h17
   · rw [act.2.1 .x28,if_neg (by decide)]; exact h28
 case lpStore =>
   obtain ⟨k,hk,h7,h17,h28,hok⟩:=hu
   obtain ⟨hm,hval,ht,hreg⟩:=act
   rw [hm]; dsimp only [inv]
   refine ⟨k,hk,(hreg .x7).trans h7,(hreg .x17).trans h17,(hreg .x28).trans h28,?_⟩
   rw [ht]; unfold ownerSlotOk; rw [getWord32_setPC]; unfold MachineState.getWord32
   have haddr_nat : (u.getReg .x17 + 0).toNat=0xfed538 + 2 * k:=by
     rw [h17,word,BitVec.toNat_add,BitVec.toNat_ofNat]
     change ((0xfed538 + 2 * k) % 2 ^ 64 + 0) % 2 ^ 64=0xfed538 + 2 * k
     omega
   rw [store_getMem_outside u .h (u.getReg .x17 + 0) _ (alignToDword (word 0xfed4cc)) hval
     (by decide) (by
       change (u.getReg .x17 + 0).toNat < 0xfed4c8∨0xfed4c8 + 8 ≤ (u.getReg .x17 + 0).toNat
       rw [haddr_nat]; omega)]
   exact hok
 case lpIncA7 =>
   obtain ⟨k,hk,h7,h17,h28,hok⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨k,hk,?_,?_,?_,ownerSlotOk_of_mem hok act.2.2⟩
   · rw [act.2.1 .x7,if_neg (by decide)]; exact h7
   · rw [act.2.1 .x17,if_pos rfl,Src.eval,Src.eval,h17]
     apply BitVec.eq_of_toNat_eq
     change (word (0xfed538 + 2 * k) + 2#64).toNat=(word (0xfed538 + 2 * (k + 1))).toNat
     rw [word,word,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
     omega
   · rw [act.2.1 .x28,if_neg (by decide)]; exact h28
 case lpIncA5 =>
   obtain ⟨k,hk,h7,h17,h28,hok⟩:=hu
   have hmem:=noStore_mem act.2.2
   rw [act.1]; dsimp only [inv]
   exact ⟨k, hk, (act.2.1 .x7 (by simp)).trans h7, (act.2.1 .x17 (by simp)).trans h17,
     (act.2.1 .x28 (by simp)).trans h28,ownerSlotOk_of_mem hok hmem⟩
 case lpBr =>
   obtain ⟨k,hk,h7,h17,h28,hok⟩:=hu
   obtain ⟨hm,hreg,hmem⟩:=act
   have hcmp : CmpOp.ne.eval (u.getReg .x7) (u.getReg .x28)=decide (k + 1 ≠ 38):=by
     rw [h7,h28]; simp only [CmpOp.eval]
     by_cases hne : k + 1=38
     · rw [hne]; simp
     · have hne' : word (k + 1) ≠ word 38 := by
         intro he
         have hv:=congrArg BitVec.toNat he
         rw [word,word,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by decide)] at hv
         exact hne hv
       simp [hne,hne']
   rw [hcmp] at hm
   by_cases hne : k + 1 ≠ 38
   · rw [if_pos (decide_eq_true hne)] at hm
     rw [hm]; dsimp only [inv]
     exact ⟨k + 1, by omega, (hreg .x7).trans h7, (hreg .x17).trans h17, (hreg .x28).trans h28,
       ownerSlotOk_of_mem hok hmem⟩
   · rw [if_neg (by simp [hne])] at hm
     rw [hm]; dsimp only [inv]
     exact ⟨ownerSlotOk_of_mem hok hmem,mark_eq_mid2 hm⟩
 case mid2 =>
   obtain ⟨hm,_,hmem⟩:=act
   have hmem' : (∀ a, t.getMem a = u.getMem a) ∨
       (∃ k rs1 rs2 off,safeStore k rs1 off=true ∧
         accessValid (u.getReg rs1 + off) k.width=true ∧
         t=(k.write u (u.getReg rs1 + off) (u.getReg rs2)).setPC (u.pc + 4)):=by
     rcases hmem with h1 | h2 | ⟨hf,_⟩
     · exact Or.inl h1
     · exact Or.inr h2
     · cases hf
   have hok' := safeStore_preserves_owner key sign m pk sig h hru (by have := hu.2; omega) hu.1 hmem'
   rcases hm with hm | hm | hm | hm | hm
   · rw [hm]; exact ⟨hok',mark_eq_mid2 hm⟩
   · rw [hm]; exact hok'
   · rw [hm]; exact ⟨hok',mark_eq_ldOwner hm⟩
   · rw [hm]; exact hok'
   · rw [hm]; trivial
 case ec1 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨ownerSlotOk_of_mem hu act.2.2,?_⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case ec2 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨ownerSlotOk_of_mem hu.1 act.2.2,?_,mark_eq_ec3 act.1⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,hu.2]; decide
 case ec3 =>
   rw [act.1]; dsimp only [inv]
   have hsp : u.getReg .x2=word 0xfed3f0:=sp_main key sign m pk sig h hru (by have:=hu.2.2; omega)
   refine ⟨ownerSlotOk_of_mem hu.1 act.2.2,?_⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,hsp,hu.2.1]; decide
 case ecPost =>
   obtain ⟨hm,hreg,hmem⟩:=act
   have hok' : ownerSlotOk t := by
     rcases hmem with hsame | ⟨_,_,_,_,hs,_,_⟩ | ⟨_,ans,rfl⟩
     · exact ownerSlotOk_of_mem hu.1 hsame
     · simp [noStore] at hs
     · unfold ownerSlotOk MachineState.getWord32
       rw [writeHash_getMem_outside u ans (alignToDword (word 0xfed4cc))
         (by rw [hu.2]; decide) (by rw [hu.2]; left; decide)]
       exact hu.1
   rcases hm with hm | hm
   · rw [hm]; exact ⟨hok',(hreg .x12 (by simp)).trans hu.2⟩
   · rw [hm]; exact ⟨hok',mark_eq_mid2 hm⟩
 case ldOwner =>
   obtain ⟨hm,_,hreg,hmem⟩:=act
   rw [hm]; dsimp only [inv]
   have hsp : u.getReg .x2=word 0xfed3f0:=sp_main key sign m pk sig h hru (by rw [hu.2]; decide)
   have haddr : u.getReg .x2 + word 0xdc=word 0xfed4cc:=by rw [hsp]; decide
   refine ⟨ownerSlotOk_of_mem hu.1 hmem,?_⟩
   rw [hreg .x15,if_pos rfl,haddr]; dsimp only [LoadKind.read]
   obtain ⟨hlo,hhi⟩:=hu.1
   have hv : u.getWord32 (word 0xfed4cc)=BitVec.ofNat 32 4 ∨
       u.getWord32 (word 0xfed4cc)=BitVec.ofNat 32 5 ∨
       u.getWord32 (word 0xfed4cc)=BitVec.ofNat 32 6:=by
     rcases (show (u.getWord32 (word 0xfed4cc)).toNat=4 ∨
         (u.getWord32 (word 0xfed4cc)).toNat=5 ∨
         (u.getWord32 (word 0xfed4cc)).toNat=6 by omega) with h4 | h5 | h6
     · exact Or.inl (BitVec.eq_of_toNat_eq h4)
     · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h5))
     · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h6))
   rcases hv with h4 | h5 | h6 <;> [rw [h4]; rw [h5]; rw [h6]] <;> decide
 case preDec =>
   have hmem:=noStore_mem act.2.2
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨ownerSlotOk_of_mem hu.1 hmem,by rw [act.2.1 .x15 (by simp)]; exact hu.2⟩)
 case dec1 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨ownerSlotOk_of_mem hu.1 act.2.2,?_⟩
   rw [act.2.1 .x15,if_pos rfl,Src.eval,Src.eval]
   rcases hu.2 with h4 | h5 | h6 <;> [rw [h4]; rw [h5]; rw [h6]] <;> decide
 case shl32 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨ownerSlotOk_of_mem hu.1 act.2.2,?_⟩
   rw [act.2.1 .x15,if_pos rfl,Src.eval,Src.eval]
   rcases hu.2 with h3 | h4 | h5 <;> [rw [h3]; rw [h4]; rw [h5]] <;> decide
 case shr32 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨ownerSlotOk_of_mem hu.1 act.2.2,?_⟩
   rw [act.2.1 .x15,if_pos rfl,Src.eval,Src.eval]
   rcases hu.2 with h3 | h4 | h5 <;> [rw [h3]; rw [h4]; rw [h5]] <;> decide
 case preTest =>
   have hmem:=noStore_mem act.2.2
   rcases act.1 with hm | hm | hm | hm
   · rw [hm]; exact ⟨ownerSlotOk_of_mem hu.1 hmem,by rw [act.2.1 .x15 (by simp)]; exact hu.2⟩
   · rw [hm]; exact ownerSlotOk_of_mem hu.1 hmem
   · rw [hm]; exact ⟨ownerSlotOk_of_mem hu.1 hmem,mark_eq_mid2 hm⟩
   · rw [hm]; trivial
 case postTest =>
   have hmem:=noStore_mem act.2.2
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact ownerSlotOk_of_mem hu hmem
   · rw [hm]; exact ⟨ownerSlotOk_of_mem hu hmem,mark_eq_mid2 hm⟩
   · rw [hm]; trivial
end OwnerSite
end A156.EntryReads
end
