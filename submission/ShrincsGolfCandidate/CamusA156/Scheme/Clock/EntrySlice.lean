-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.DirectMeter
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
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
 | .live,s,_=>s.getReg .x13=word 0xfcd360
theorem holds (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2745)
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
   have hsp : u.getReg .x2=word 0xfcc250:=sp_main key sign m pk sig h hru (by rw [hu.2]; decide)
   rw [act.2 .x13,if_pos rfl,Src.eval,Src.eval,hsp,hu.1]; decide
 case live =>
   rcases act.1 with hm | hm
   · rw [hm]; exact (act.2 .x13 (by simp)).trans hu
   · rw [hm]; trivial
end A3
theorem a3_main (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2745)
  (h : Hash) {s : MachineState} {layer : Nat}
  (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
  (hm : 0x14e0 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x33d8) :
  s.getReg .x13=word 0xfcd360:=by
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
 a == 0x1c6c || a == 0x1d38 || a == 0x1df0 || a == 0x1ecc || a == 0x1fa8 ||
 a == 0x2084 || a == 0x2194 || a == 0x225c || a == 0x233c || a == 0x23e8 || a == 0x25a4
private def isEc2 (a : Nat) : Bool :=
 a == 0x1c70 || a == 0x1d3c || a == 0x1df4 || a == 0x1ed0 || a == 0x1fac ||
 a == 0x2088 || a == 0x2198 || a == 0x2260 || a == 0x2340 || a == 0x23ec || a == 0x25a8
private def isEc3 (a : Nat) : Bool :=
 a == 0x1c74 || a == 0x1d40 || a == 0x1df8 || a == 0x1ed4 || a == 0x1fb0 ||
 a == 0x208c || a == 0x219c || a == 0x2264 || a == 0x2344 || a == 0x23f0 || a == 0x25ac
private def isEcPost (a : Nat) : Bool :=
 a == 0x1c78 ||
 a == 0x1d44 || a == 0x1d48 || a == 0x1dfc || a == 0x1e00 ||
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
 let v:=(s.getWord32 (word 0xfcc32c)).toNat
 4 ≤ v∧v ≤ 6
private theorem safeStore_preserves_owner (key sign : Image) (m : ShrincsGolf.Message)
   (pk : PublicKey) (sig : Bytes 2745) (h : Hash) {u t : MachineState} {layer : Nat}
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
   · have hsp : u.getReg .x2 = word 0xfcc250 := sp_main key sign m pk sig h hru (by omega)
     rcases hsp_case with ⟨rfl,rfl⟩ | hoff
     · rw [hsp]
       have haddr : word 0xfcc250 + word 0xd8=word 0xfcc328:=by decide
       rw [haddr]
       rw [getWord32_store_w_other u (word 0xfcc328) _ (word 0xfcc32c) (by decide) (by decide)]
       exact hok
     · unfold MachineState.getWord32
       have haddr_nat : (u.getReg .x2 + off).toNat=0xfcc250 + off.toNat:=by
         rw [hsp,word,BitVec.toNat_add,BitVec.toNat_ofNat,
           Nat.mod_eq_of_lt (by decide : 0xfcc250 < 2 ^ 64),
           Nat.mod_eq_of_lt (by rcases hoff with h1 | ⟨_,h2⟩ <;> omega)]
       rw [store_getMem_outside u k (u.getReg .x2 + off) _ (alignToDword (word 0xfcc32c)) hval
         (by decide) (by
           change (u.getReg .x2 + off).toNat < 0xfcc328∨0xfcc328 + 8 ≤ (u.getReg .x2 + off).toNat
           rw [haddr_nat]; rcases hoff with h1 | ⟨h1,_⟩ <;> omega)]
       exact hok
   · have ha3 : u.getReg .x13 = word 0xfcd360 := a3_main key sign m pk sig h hru (by omega)
     unfold MachineState.getWord32
     have haddr_nat : (u.getReg .x13 + off).toNat=0xfcd360 + off.toNat:=by
       rw [ha3,word,BitVec.toNat_add,BitVec.toNat_ofNat,
         Nat.mod_eq_of_lt (by decide : 0xfcd360 < 2 ^ 64),
         Nat.mod_eq_of_lt (by omega)]
     rw [store_getMem_outside u k (u.getReg .x13 + off) _ (alignToDword (word 0xfcc32c)) hval
       (by decide) (by
         change (u.getReg .x13 + off).toNat < 0xfcc328∨0xfcc328 + 8 ≤ (u.getReg .x13 + off).toNat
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
 | .lpMid,s,_=>s.getReg .x7=0∧s.getReg .x17=word 0xfcc398∧ownerSlotOk s
 | .lpT3,s,_=>s.getReg .x7=0∧s.getReg .x17=word 0xfcc398∧ownerSlotOk s
 | .lpBody,s,_ => ∃ k : Nat,k < 38∧s.getReg .x7=word k ∧
                      s.getReg .x17=word (0xfcc398 + 2 * k)∧s.getReg .x28=word 38∧ownerSlotOk s
 | .lpIncT2,s,_ => ∃ k : Nat,k < 38∧s.getReg .x7=word k ∧
                      s.getReg .x17=word (0xfcc398 + 2 * k)∧s.getReg .x28=word 38∧ownerSlotOk s
 | .lpStore,s,_ => ∃ k : Nat,k < 38∧s.getReg .x7=word (k + 1) ∧
                      s.getReg .x17=word (0xfcc398 + 2 * k)∧s.getReg .x28=word 38∧ownerSlotOk s
 | .lpIncA7,s,_ => ∃ k : Nat,k < 38∧s.getReg .x7=word (k + 1) ∧
                      s.getReg .x17=word (0xfcc398 + 2 * k)∧s.getReg .x28=word 38∧ownerSlotOk s
 | .lpIncA5,s,_ => ∃ k : Nat,k < 38∧s.getReg .x7=word (k + 1) ∧
                      s.getReg .x17=word (0xfcc398 + 2 * (k + 1))∧s.getReg .x28=word 38∧ownerSlotOk s
 | .lpBr,s,_ => ∃ k : Nat,k < 38∧s.getReg .x7=word (k + 1) ∧
                      s.getReg .x17=word (0xfcc398 + 2 * (k + 1))∧s.getReg .x28=word 38∧ownerSlotOk s
 | .mid2,s,_=>ownerSlotOk s∧0x1680 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x25e0
 | .ec1,s,_=>ownerSlotOk s
 | .ec2,s,_=>ownerSlotOk s∧s.getReg .x12=word 0x11
 | .ec3,s,_=>ownerSlotOk s∧s.getReg .x12=word 0x1100∧0x1680 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x25e0
 | .ecPost,s,_=>ownerSlotOk s∧s.getReg .x12=word 0xfcd350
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
theorem holds (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2745)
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
   have hsp : u.getReg .x2=word 0xfcc250:=sp_main key sign m pk sig h hru (by rw [hu.2.2]; decide)
   have haddr : u.getReg .x2 + word 0xdc=word 0xfcc32c:=by rw [hsp]; decide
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
   have hsp : u.getReg .x2=word 0xfcc250:=sp_main key sign m pk sig h hru (by rw [hu.2.2]; decide)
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
   have haddr_nat : (u.getReg .x17 + 0).toNat=0xfcc398 + 2 * k:=by
     rw [h17,word,BitVec.toNat_add,BitVec.toNat_ofNat]
     change ((0xfcc398 + 2 * k) % 2 ^ 64 + 0) % 2 ^ 64=0xfcc398 + 2 * k
     omega
   rw [store_getMem_outside u .h (u.getReg .x17 + 0) _ (alignToDword (word 0xfcc32c)) hval
     (by decide) (by
       change (u.getReg .x17 + 0).toNat < 0xfcc328∨0xfcc328 + 8 ≤ (u.getReg .x17 + 0).toNat
       rw [haddr_nat]; omega)]
   exact hok
 case lpIncA7 =>
   obtain ⟨k,hk,h7,h17,h28,hok⟩:=hu
   rw [act.1]; dsimp only [inv]
   refine ⟨k,hk,?_,?_,?_,ownerSlotOk_of_mem hok act.2.2⟩
   · rw [act.2.1 .x7,if_neg (by decide)]; exact h7
   · rw [act.2.1 .x17,if_pos rfl,Src.eval,Src.eval,h17]
     apply BitVec.eq_of_toNat_eq
     change (word (0xfcc398 + 2 * k) + 2#64).toNat=(word (0xfcc398 + 2 * (k + 1))).toNat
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
   have hsp : u.getReg .x2=word 0xfcc250:=sp_main key sign m pk sig h hru (by have:=hu.2.2; omega)
   refine ⟨ownerSlotOk_of_mem hu.1 act.2.2,?_⟩
   rw [act.2.1 .x12,if_pos rfl,Src.eval,Src.eval,hsp,hu.2.1]; decide
 case ecPost =>
   obtain ⟨hm,hreg,hmem⟩:=act
   have hok' : ownerSlotOk t := by
     rcases hmem with hsame | ⟨_,_,_,_,hs,_,_⟩ | ⟨_,ans,rfl⟩
     · exact ownerSlotOk_of_mem hu.1 hsame
     · simp [noStore] at hs
     · unfold ownerSlotOk MachineState.getWord32
       rw [writeHash_getMem_outside u ans (alignToDword (word 0xfcc32c))
         (by rw [hu.2]; decide) (by rw [hu.2]; left; decide)]
       exact hu.1
   rcases hm with hm | hm
   · rw [hm]; exact ⟨hok',(hreg .x12 (by simp)).trans hu.2⟩
   · rw [hm]; exact ⟨hok',mark_eq_mid2 hm⟩
 case ldOwner =>
   obtain ⟨hm,_,hreg,hmem⟩:=act
   rw [hm]; dsimp only [inv]
   have hsp : u.getReg .x2=word 0xfcc250:=sp_main key sign m pk sig h hru (by rw [hu.2]; decide)
   have haddr : u.getReg .x2 + word 0xdc=word 0xfcc32c:=by rw [hsp]; decide
   refine ⟨ownerSlotOk_of_mem hu.1 hmem,?_⟩
   rw [hreg .x15,if_pos rfl,haddr]; dsimp only [LoadKind.read]
   obtain ⟨hlo,hhi⟩:=hu.1
   have hv : u.getWord32 (word 0xfcc32c)=BitVec.ofNat 32 4 ∨
       u.getWord32 (word 0xfcc32c)=BitVec.ofNat 32 5 ∨
       u.getWord32 (word 0xfcc32c)=BitVec.ofNat 32 6:=by
     rcases (show (u.getWord32 (word 0xfcc32c)).toNat=4 ∨
         (u.getWord32 (word 0xfcc32c)).toNat=5 ∨
         (u.getWord32 (word 0xfcc32c)).toNat=6 by omega) with h4 | h5 | h6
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
section
namespace A156.EntryReads
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter A156.Yukon
open A156.Clock A156.Clock.Ratio A156.Clock.Local A156.Clock.Local.Data
open ShrincsGolfCandidate.M167_2832.Machine.Rv
namespace LayerConst
inductive Tag
 | out | l1 | l2 | l3 | l4 | l5 | l6 | l7 | loop | t6tmp | t6set
 deriving DecidableEq,Repr
def mark (p : Word) : Tag :=
 let a:=p.toNat
 if a=0x2704 then .l1
 else if a=0x2708 then .l2
 else if a=0x270c then .l3
 else if a=0x2710 then .l4
 else if 0x2714 ≤ a∧a ≤ 0x2724 then .l5
 else if a=0x2728 then .l6
 else if a=0x272c then .l7
 else if 0x2730 ≤ a∧a ≤ 0x3364 then
  if (0x29f8 ≤ a∧a ≤ 0x2fc0)∨(0x31e4 ≤ a∧a ≤ 0x31f0) then .t6tmp
  else if a=0x31f4∨a=0x2fc4 then .t6set
  else .loop
 else if 0x3b0c ≤ a ∧ a < 0x4000 then .t6tmp
 else .out
def rule : Tag→ Rule Tag
 | .out => .pass [] [.out,.l1]
 | .l1 => .alu .x10 .add (.imm (luiVal (BitVec.ofNat 20 1))) (.imm 0) .l2
 | .l2 => .alu .x10 (.w .add) (.reg .x10) (.imm (signExtend12 (BitVec.ofNat 12 0x1a8))) .l3
 | .l3 => .alu .x19 .add (.reg .x2) (.reg .x10) .l4
 | .l4 => .alu .x20 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 0x30))) .l5
 | .l5 => .pass [.x19,.x20] [.l5,.l6]
 | .l6 => .alu .x31 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 1))) .l7
 | .l7 => .alu .x27 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 0x18))) .loop
 | .loop => .pass [.x19,.x20,.x27,.x31] [.loop,.t6tmp,.t6set,.out]
 | .t6tmp => .pass [.x19,.x20,.x27] [.t6tmp,.t6set,.out]
 | .t6set => .alu .x31 .add (.reg .x0) (.imm (signExtend12 (BitVec.ofNat 12 1))) .loop
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
def inv : Tag→ MachineState→ Nat→ Prop
 | .out,_,_=>True
 | .l1,_,_=>True
 | .l2,s,_=>s.getReg .x10=word 0x1000
 | .l3,s,_=>s.getReg .x10=word 0x11a8∧s.pc=word 0x270c
 | .l4,s,_=>s.getReg .x19=word 0xfcd3f8
 | .l5,s,_=>s.getReg .x19=word 0xfcd3f8∧s.getReg .x20=word 0x30
 | .l6,s,_=>s.getReg .x19=word 0xfcd3f8∧s.getReg .x20=word 0x30
 | .l7,s,_=>s.getReg .x19=word 0xfcd3f8∧s.getReg .x20=word 0x30∧s.getReg .x31=1
 | .loop,s,_=>s.getReg .x19=word 0xfcd3f8∧s.getReg .x20=word 0x30 ∧
          s.getReg .x27=word 0x18∧s.getReg .x31=1
 | .t6tmp,s,_=>s.getReg .x19=word 0xfcd3f8∧s.getReg .x20=word 0x30 ∧
          s.getReg .x27=word 0x18
 | .t6set,s,_=>s.getReg .x19=word 0xfcd3f8∧s.getReg .x20=word 0x30 ∧
          s.getReg .x27=word 0x18
theorem holds (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2745)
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
 case l1 =>
   rw [act.1]; dsimp only [inv]
   rw [act.2 .x10,if_pos rfl,Src.eval,Src.eval]; decide
 case l2 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_⟩
   · rw [act.2 .x10,if_pos rfl,Src.eval,Src.eval,hu]; decide
   · have hmt : mark t.pc = .l3:=act.1
     unfold mark at hmt; dsimp only at hmt
     split at hmt
     · cases hmt
     · split at hmt
       · cases hmt
       · split at hmt
         · next he=>exact BitVec.eq_of_toNat_eq he
         · repeat (split at hmt <;> try cases hmt)
 case l3 =>
   rw [act.1]; dsimp only [inv]
   have hsp : u.getReg .x2=word 0xfcc250:=sp_main key sign m pk sig h hru (by rw [hu.2]; decide)
   rw [act.2 .x19,if_pos rfl,Src.eval,Src.eval,hsp,hu.1]; decide
 case l4 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_⟩
   · rw [act.2 .x19,if_neg (by decide)]; exact hu
   · rw [act.2 .x20,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case l5 =>
   rcases act.1 with hm | hm <;>
     (rw [hm]; exact ⟨(act.2 .x19 (by simp)).trans hu.1,(act.2 .x20 (by simp)).trans hu.2⟩)
 case l6 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_,?_⟩
   · rw [act.2 .x19,if_neg (by decide)]; exact hu.1
   · rw [act.2 .x20,if_neg (by decide)]; exact hu.2
   · rw [act.2 .x31,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
 case l7 =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_,?_,?_⟩
   · rw [act.2 .x19,if_neg (by decide)]; exact hu.1
   · rw [act.2 .x20,if_neg (by decide)]; exact hu.2.1
   · rw [act.2 .x27,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
   · rw [act.2 .x31,if_neg (by decide)]; exact hu.2.2
 case loop =>
   rcases act.1 with hm | hm | hm | hm
   · rw [hm]; exact ⟨(act.2 .x19 (by simp)).trans hu.1, (act.2 .x20 (by simp)).trans hu.2.1,
       (act.2 .x27 (by simp)).trans hu.2.2.1,(act.2 .x31 (by simp)).trans hu.2.2.2⟩
   · rw [hm]; exact ⟨(act.2 .x19 (by simp)).trans hu.1, (act.2 .x20 (by simp)).trans hu.2.1,
       (act.2 .x27 (by simp)).trans hu.2.2.1⟩
   · rw [hm]; exact ⟨(act.2 .x19 (by simp)).trans hu.1, (act.2 .x20 (by simp)).trans hu.2.1,
       (act.2 .x27 (by simp)).trans hu.2.2.1⟩
   · rw [hm]; trivial
 case t6tmp =>
   rcases act.1 with hm | hm | hm
   · rw [hm]; exact ⟨(act.2 .x19 (by simp)).trans hu.1, (act.2 .x20 (by simp)).trans hu.2.1,
       (act.2 .x27 (by simp)).trans hu.2.2⟩
   · rw [hm]; exact ⟨(act.2 .x19 (by simp)).trans hu.1, (act.2 .x20 (by simp)).trans hu.2.1,
       (act.2 .x27 (by simp)).trans hu.2.2⟩
   · rw [hm]; trivial
 case t6set =>
   rw [act.1]; dsimp only [inv]
   refine ⟨?_,?_,?_,?_⟩
   · rw [act.2 .x19,if_neg (by decide)]; exact hu.1
   · rw [act.2 .x20,if_neg (by decide)]; exact hu.2.1
   · rw [act.2 .x27,if_neg (by decide)]; exact hu.2.2
   · rw [act.2 .x31,if_pos rfl,Src.eval,Src.eval,show u.getReg .x0=0 from rfl]; decide
end LayerConst
theorem layer_regs (key sign : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2745)
   (h : Hash) {s : MachineState} {layer : Nat}
   (hr : Reach h verifyImage (Data.start key sign m pk sig) s layer)
   (hl : 0x2730 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x3364) :
   s.getReg .x19=word 0xfcd3f8∧s.getReg .x20=word 0x30∧s.getReg .x27=word 0x18:=by
 have hi:=LayerConst.holds key sign m pk sig h hr
 unfold LayerConst.mark at hi
 have h1 : s.pc.toNat ≠ 0x2704:=by omega
 have h2 : s.pc.toNat ≠ 0x2708:=by omega
 have h3 : s.pc.toNat ≠ 0x270c:=by omega
 have h4 : s.pc.toNat ≠ 0x2710:=by omega
 have h5 : ¬ (0x2714 ≤ s.pc.toNat∧s.pc.toNat ≤ 0x2724):=by omega
 have h6 : s.pc.toNat ≠ 0x2728:=by omega
 have h7 : s.pc.toNat ≠ 0x272c:=by omega
 simp only [h1,h2,h3,h4,h5,h6,h7,hl,and_self,↓reduceIte] at hi
 split at hi
 · exact hi
 · split at hi
   · exact hi
   · exact ⟨hi.1,hi.2.1,hi.2.2.1⟩
end A156.EntryReads
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
structure CheckAt (s t : MachineState) (P : Prop) : Prop where
 pass : P→ ∃ n c,Steps verifyImage s n c t
 fail : ¬P→ ∃ u n c,Steps verifyImage s n c u∧u.pc=0x1070 ∧
  u.getReg .x2=word 0xfcc250∧u.getReg .x10 ≠ 0
variable {s t u : MachineState} {P Q : Prop}
theorem CheckAt.iff (a : CheckAt s t P) (e : P ↔ Q) : CheckAt s t Q :=
 ⟨fun q=>a.pass (e.mpr q),fun nq=>a.fail (fun p=>nq (e.mp p))⟩
theorem CheckAt.seq (a : CheckAt s t P) (b : P→ CheckAt t u Q) :
   CheckAt s u (P∧Q):=by
 constructor
 · rintro ⟨hp,hq⟩
   obtain ⟨_,_,x⟩:=a.pass hp
   obtain ⟨_,_,y⟩:=(b hp).pass hq
   exact ⟨_,_,x.trans y⟩
 intro bad
 by_cases hp : P
 · obtain ⟨_,_,x⟩:=a.pass hp
   obtain ⟨st,_,_,y,r⟩:=(b hp).fail (fun hq=>bad ⟨hp,hq⟩)
   exact ⟨st,_,_,x.trans y,r⟩
 exact a.fail hp
theorem CheckAt.ult {n c : Nat} {i : Instruction} {a b : Reg} {off : Word}
    (path : Steps verifyImage s n c t) (hf : fetch verifyImage t=some i)
    (hc : classify i=some (.branch .ltu a b off)) (target : t.pc + off=0x1070)
    (sp : t.getReg .x2=word 0xfcc250) (status : t.getReg .x10 ≠ 0) :
    CheckAt s (t.setPC (t.pc+4)) ((t.getReg b).toNat ≤ (t.getReg a).toNat):=by
  have taken (h : (t.getReg a).toNat < (t.getReg b).toNat) :
      ordinaryStep t i=some (t.setPC 0x1070):=by
    rw [classify_sound hc,Micro.exec,CmpOp.eval,
        if_pos (BitVec.ult_iff_toNat_lt.mpr h),target]
  constructor
  · intro le
    have step : ordinaryStep t i=some (t.setPC (t.pc+4)):=by
      rw [classify_sound hc,Micro.exec,CmpOp.eval,
          if_neg (fun h=>not_lt_of_ge le (BitVec.ult_iff_toNat_lt.mp h))]
    exact ⟨_,_,path.trans (Steps.step hf step (.refl _))⟩
  intro bad
  exact ⟨_,_,_,path.trans (Steps.step hf (taken (Nat.lt_of_not_ge bad)) (.refl _)),rfl,sp,status⟩
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
shrincs_block guard1:=pathRun {} verifyImage 0x126c 7 0x1254 SymState.init
def test1 (s : MachineState):=guard1.res.toState s
def next1 (s : MachineState):=(test1 s).setPC 0x1270
def compare1 (s : MachineState) :=
 ((test1 s).getReg .x14).toNat ≤ ((test1 s).getReg .x11).toNat
theorem guard1_steps (s : MachineState) (pc : s.pc=0x1254)
  (sp : s.getReg .x2=word 0xfcc250) :
  CheckAt s (next1 s) (compare1 s):=by
 have path : Steps verifyImage s 6 6 (test1 s):=by
  apply Steps.of_eq (Entry.setup guard1 pc ?_) rfl rfl
  simp only [Result.obligs,guard1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
  decide +kernel
 have addr : (test1 s).pc=0x126c:=rfl
 have hf : fetch verifyImage (test1 s)=some (.base (.BLTU .x11 .x14 0x1e04)):=by
  unfold fetch
  rw [addr]
  rfl
 exact CheckAt.ult (a:=.x11) (b:=.x14) (off:=0xfffffffffffffe04)
  path hf rfl (by rw [addr]; decide +kernel) sp (by change (11:Word) ≠ 0; decide)
shrincs_block guard2:=pathRun {} verifyImage 0x1284 6 0x1270 SymState.init
def test2 (s : MachineState):=guard2.res.toState s
def next2 (s : MachineState):=(test2 s).setPC 0x1288
def compare2 (s : MachineState) :=
 ((test2 s).getReg .x11).toNat ≤ ((test2 s).getReg .x12).toNat
theorem guard2_steps (s : MachineState) (pc : s.pc=0x1270)
  (sp : s.getReg .x2=word 0xfcc250) (status : s.getReg .x10 ≠ 0) :
  CheckAt s (next2 s) (compare2 s):=by
 have path : Steps verifyImage s 5 5 (test2 s):=by
  apply Steps.of_eq (Entry.setup guard2 pc ?_) rfl rfl
  simp only [Result.obligs,guard2.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
  decide +kernel
 have addr : (test2 s).pc=0x1284:=rfl
 have hf : fetch verifyImage (test2 s)=some (.base (.BLTU .x12 .x11 0x1dec)):=by
  unfold fetch
  rw [addr]
  rfl
 exact CheckAt.ult (a:=.x12) (b:=.x11) (off:=0xfffffffffffffdec)
  path hf rfl (by rw [addr]; decide +kernel) sp status
shrincs_block guard3:=pathRun {} verifyImage 0x1298 5 0x1288 SymState.init
def test3 (s : MachineState):=guard3.res.toState s
def next3 (s : MachineState):=(test3 s).setPC 0x129c
def compare3 (s : MachineState) :=
 ((test3 s).getReg .x15).toNat ≤ ((test3 s).getReg .x12).toNat
theorem guard3_steps (s : MachineState) (pc : s.pc=0x1288)
  (sp : s.getReg .x2=word 0xfcc250) (status : s.getReg .x10 ≠ 0) :
  CheckAt s (next3 s) (compare3 s):=by
 have path : Steps verifyImage s 4 4 (test3 s):=by
  apply Steps.of_eq (Entry.setup guard3 pc ?_) rfl rfl
  simp only [Result.obligs,guard3.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,sp]
  decide +kernel
 have addr : (test3 s).pc=0x1298:=rfl
 have hf : fetch verifyImage (test3 s)=some (.base (.BLTU .x12 .x15 0x1dd8)):=by
  unfold fetch
  rw [addr]
  rfl
 exact CheckAt.ult (a:=.x12) (b:=.x15) (off:=0xfffffffffffffdd8)
  path hf rfl (by rw [addr]; decide +kernel) sp status
shrincs_block guard4:=pathRun {} verifyImage 0x12d4 15 0x129c SymState.init
def test4 (s : MachineState):=guard4.res.toState s
def next4 (s : MachineState):=(test4 s).setPC 0x12d8
def compare4 (s : MachineState) :=
 ((test4 s).getReg .x12).toNat ≤ ((test4 s).getReg .x13).toNat
theorem guard4_steps (s : MachineState) (pc : s.pc=0x129c)
  (sp : s.getReg .x2=word 0xfcc250) (status : s.getReg .x10 ≠ 0) :
  CheckAt s (next4 s) (compare4 s):=by
 have path : Steps verifyImage s 14 23 (test4 s):=by
  apply Steps.of_eq (Entry.setup guard4 pc ?_) rfl rfl
  exact True.intro
 have addr : (test4 s).pc=0x12d4:=rfl
 have hf : fetch verifyImage (test4 s)=some (.base (.BLTU .x13 .x12 0x1d9c)):=by
  unfold fetch
  rw [addr]
  rfl
 exact CheckAt.ult (a:=.x13) (b:=.x12) (off:=0xfffffffffffffd9c)
  path hf rfl (by rw [addr]; decide +kernel) sp status
shrincs_block guard5:=pathRun {} verifyImage 0x1330 23 0x12d8 SymState.init
def test5 (s : MachineState):=guard5.res.toState s
def next5 (s : MachineState):=(test5 s).setPC 0x1334
def compare5 (s : MachineState) :=
 ((test5 s).getReg .x12).toNat ≤ ((test5 s).getReg .x13).toNat
theorem guard5_steps (s : MachineState) (pc : s.pc=0x12d8)
  (sp : s.getReg .x2=word 0xfcc250) (base : s.getReg .x8=word 0xfcc450) :
  CheckAt s (next5 s) (compare5 s):=by
 have path : Steps verifyImage s 22 37 (test5 s):=by
  apply Steps.of_eq (Entry.setup guard5 pc ?_) rfl rfl
  simp only [Result.obligs,guard5.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base]
  decide +kernel
 have addr : (test5 s).pc=0x1330:=rfl
 have hf : fetch verifyImage (test5 s)=some (.base (.BLTU .x13 .x12 0x1d40)):=by
  unfold fetch
  rw [addr]
  rfl
 exact CheckAt.ult (a:=.x13) (b:=.x12) (off:=0xfffffffffffffd40)
  path hf rfl (by rw [addr]; decide +kernel) sp (by change (12:Word) ≠ 0; decide)
theorem kept5 (s : MachineState) :
  (next5 s).pc=0x1334∧(next5 s).getReg .x2=s.getReg .x2 ∧
  (next5 s).getReg .x8=s.getReg .x8∧(next5 s).getMem=s.getMem :=
 ⟨rfl,rfl,rfl,rfl⟩
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
attribute [local irreducible] verifyImage
def limbs (z : BitVec 256) : Limbs:=(A156.Sampling.fields z.toNat).v
theorem limb1 (z : BitVec 256) :
  (z.extractLsb' 64 64).toNat / 16 = (limbs z).f₁ := by
 rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
 change z.toNat/2^64 % (16*2^60)/16=z.toNat/2^68 % 2^60
 rw [Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul]
 rfl
theorem limb2 (z : BitVec 256) :
  (z.extractLsb' 128 64).toNat / 32 = (limbs z).f₂ := by
 rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
 change z.toNat/2^128 % (32*2^59)/32=z.toNat/2^68/2^60/32 % 2^59
 rw [Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul z.toNat (2^68) (2^60)]
 rfl
theorem limb3 (z : BitVec 256) :
  (z.extractLsb' 192 64).toNat / 16 = (limbs z).f₃ := by
 rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
 have h : z.toNat/2^192 < 2^64:=(Nat.div_lt_iff_lt_mul (by decide : 0<2^192)).mpr z.isLt
 rw [Nat.mod_eq_of_lt h]
 change z.toNat/2^192/16=z.toNat/2^68/2^60/32/2^59/16
 simp only [Nat.div_div_eq_div_mul]
 rfl
def cuts (v : Limbs):=v.f₁ < Q₁*B₁ ∧ v.f₂ < Q₂*B₂ ∧ v.f₃ < Q₃*B₃
def limbState (s : MachineState):=next3 (next2 (next1 s))
theorem first_three {s : MachineState} {z : BitVec 256}
    (pc : s.pc=0x1254) (sp : s.getReg .x2=word 0xfcc250)
    (a : s.getMem (word 0xfcc3f8) = z.extractLsb' 64 64)
    (b : s.getMem (word 0xfcc400) = z.extractLsb' 128 64)
    (c : s.getMem (word 0xfcc408) = z.extractLsb' 192 64) :
    CheckAt s (limbState s) (cuts (limbs z)) ∧
    (limbState s).getReg .x14 = z.extractLsb' 64 64 ∧
    (limbState s).getReg .x11 = z.extractLsb' 128 64 ∧
    (limbState s).getReg .x15 = z.extractLsb' 192 64 := by
  have a' : (limbState s).getReg .x14 = z.extractLsb' 64 64 := by
    change s.getMem (s.getReg .x2 + 424)=_
    rw [sp]
    exact a
  have b' : (limbState s).getReg .x11 = z.extractLsb' 128 64 := by
    change s.getMem (s.getReg .x2 + 432)=_
    rw [sp]
    exact b
  have c' : (limbState s).getReg .x15 = z.extractLsb' 192 64 := by
    change s.getMem (s.getReg .x2 + 440)=_
    rw [sp]
    exact c
  refine ⟨?_,a',b',c'⟩
  have h1:=guard1_steps s pc sp
  have h2:=guard2_steps (next1 s) rfl sp (by change (11:Word) ≠ 0; decide)
  have h3:=guard3_steps (next2 (next1 s)) rfl sp (by change (11:Word) ≠ 0; decide)
  apply (h1.seq (fun _=>h2.seq (fun _=>h3))).iff
  change ((limbState s).getReg .x14).toNat ≤ 0xffffffab8bd8dfff ∧
      ((limbState s).getReg .x11).toNat ≤ 0xffffffa96bf5ffff ∧
      ((limbState s).getReg .x15).toNat ≤ 0xfffffffdf7d7ffff ↔ _
  rw [a',b',c',cuts,←limb1,←limb2,←limb3]
  simp only [Q₁,Q₂,Q₃,B₁,B₂,B₃]
  omega
end A156.VerifyWalk
end
section
namespace A156.KG.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
theorem mulhu_toNat (a b : Word) :
  (rv64_mulhu a b).toNat=(a.toNat * b.toNat) / 2 ^ 64:=by
 unfold rv64_mulhu
 rw [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_mul,
  BitVec.toNat_setWidth,BitVec.toNat_setWidth,Nat.shiftRight_eq_div_pow]
 have ha128 : a.toNat < 2 ^ 128:=lt_trans a.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
 have hb128 : b.toNat < 2 ^ 128:=lt_trans b.isLt (Nat.pow_lt_pow_right (by decide) (by decide))
 rw [Nat.mod_eq_of_lt ha128,Nat.mod_eq_of_lt hb128]
 have h1 : a.toNat * b.toNat < 2 ^ 128:=by
  have ha:=a.isLt; have hb:=b.isLt
  have h128 : (2 : Nat) ^ 128=2 ^ 64 * 2 ^ 64:=by rw [← pow_add]
  rw [h128]; exact Nat.mul_lt_mul_of_lt_of_lt ha hb
 rw [Nat.mod_eq_of_lt h1]
 have h2 : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
  Nat.div_lt_of_lt_mul (by rwa [← pow_add])
 exact Nat.mod_eq_of_lt h2
theorem scaled_floor {N C S m d : Nat} (pm : 0 < m)
    (mag : m*C=S+d) (small : N*d < S) : N*C/S=N/m:=by
  have eq : m*(N*C)=N*S+N*d:=by
    rw [Nat.mul_left_comm,mag,Nat.mul_add]
  have first : (N*S + N*d)/S=N :=
    Nat.div_eq_of_lt_le (Nat.le_add_right _ _)
      (by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left small _)
  rw [← Nat.mul_div_mul_left (N*C) S pm,eq,Nat.mul_comm m S,← Nat.div_div_eq_div_mul,first]
theorem reciprocal_of_lt (x : Word) {m C a b d : Nat} (pm : 0 < m) (pc : C < 2^64)
    (mag : m*C=2^(64+b)+d) (small : x.toNat/2^a*d < 2^(64+b)) :
    (rv64_mulhu (x >>> a) (BitVec.ofNat 64 C) >>> b).toNat=x.toNat / (2^a*m):=by
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,mulhu_toNat,BitVec.toNat_ushiftRight,
     Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt pc,Nat.div_div_eq_div_mul,
     ← Nat.pow_add,← Nat.div_div_eq_div_mul x.toNat]
  exact scaled_floor pm mag small
theorem reciprocal (x : Word) {m C a b d : Nat} (pm : 0 < m) (pc : C < 2^64)
    (mag : m*C=2^(64+b)+d) (err : d ≤ 2^(a+b)) :
    (rv64_mulhu (x >>> a) (BitVec.ofNat 64 C) >>> b).toNat=x.toNat / (2^a*m):=by
  refine reciprocal_of_lt x pm pc mag ?_
  calc
    _ ≤ x.toNat / 2^a * 2^(a+b):=Nat.mul_le_mul_left _ err
    _=(x.toNat / 2^a * 2^a) * 2^b:=by rw [Nat.pow_add,Nat.mul_assoc]
    _ ≤ x.toNat * 2^b:=Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ < 2^64 * 2^b:=Nat.mul_lt_mul_of_pos_right x.isLt (Nat.pow_pos (by decide))
    _=2^(64+b):=(Nat.pow_add ..).symm
def magic : Word:=0x6d3a06d3a06d3a07
def q156 (x : Word):=rv64_mulhu (x >>> (1:Nat)) magic >>> (5:Nat)
def rem156 (x : Word):=x - q156 x * 150
theorem quotient (x : Word) : (q156 x).toNat=x.toNat / 150 :=
 reciprocal (m:=75) (C:=0x6d3a06d3a06d3a07) (a:=1) (b:=5) (d:=13) x
  (by decide) (by decide) (by decide) (by decide)
theorem remainder (x : Word) : (rem156 x).toNat=x.toNat % 150:=by
 have hh:=x.isLt
 rw [rem156,BitVec.toNat_sub,BitVec.toNat_mul,quotient,show (150 : Word).toNat=150 by rfl]
 omega
end A156.KG.Chain
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
attribute [local irreducible] verifyImage
open A156.KG.Chain
structure Factors (s : MachineState) : Prop where
 c1 : s.getMem (word 0xfcd680)=0xe47ee74b6150517#64
 limit : s.getMem (word 0xfcd690)=0x5e41d81c4ae2df#64
 ct : s.getMem (word 0xfcd6b0)=0x8a5efeb75e630d#64
 c3 : s.getMem (word 0xfcd700)=0x699a6180d692162d#64
def quotient1 (x : Word) : Word :=
 rv64_mulhu x 0xe47ee74b6150517#64 >>> (35 : Nat)
def quotient3 (x : Word) : Word :=
 rv64_mulhu x 0x699a6180d692162d#64 >>> (33 : Nat)
def quotientT (x : Word) : Word :=
 rv64_mulhu x 0x8a5efeb75e630d#64 >>> (8 : Nat)
theorem quotient1_ok (x : Word) :
  (quotient1 x).toNat=x.toNat / 16 / B₁ := by
 rw [Nat.div_div_eq_div_mul]
 have d:=reciprocal x (m:=16*B₁) (C:=0xe47ee74b6150517) (a:=0) (b:=35)
  (d:=31301005312) (by decide) (by decide) (by decide) (by decide)
 simpa only [quotient1,BitVec.ushiftRight_zero,Nat.pow_zero,Nat.one_mul] using d
theorem quotient3_ok (x : Word) :
  (quotient3 x).toNat=x.toNat / 16 / B₃ := by
 rw [Nat.div_div_eq_div_mul]
 have d:=reciprocal x (m:=16*B₃) (C:=0x699a6180d692162d) (a:=0) (b:=33)
  (d:=1303289856) (by decide) (by decide) (by decide) (by decide)
 simpa only [quotient3,BitVec.ushiftRight_zero,Nat.pow_zero,Nat.one_mul] using d
theorem quotientT_ok (x : Word) (hx : x.toNat < K*T) :
  (quotientT x).toNat=x.toNat / T:=by
 have small : x.toNat / 2^0 * 60704 < 2^(64+8):=by
  simp only [K,T] at hx
  omega
 have d:=reciprocal_of_lt x (m:=T) (C:=0x8a5efeb75e630d) (a:=0) (b:=8)
  (d:=60704) (by decide) (by decide) (by decide) small
 simpa only [quotientT,BitVec.ushiftRight_zero,Nat.pow_zero,Nat.one_mul] using d
theorem gate_word {z : BitVec 256} (pass : cuts (limbs z)) :
    (quotient3 (z.extractLsb' 192 64) + quotient1 (z.extractLsb' 64 64) * 885862592#64).toNat =
      gate (limbs z):=by
  have bound : (limbs z).f₁ / B₁ * Q₃ + (limbs z).f₃ / B₃ < 2^64:=by
    obtain ⟨f,_,g⟩:=pass
    simp only [Q₁,B₁,Q₃,B₃] at f g ⊢
    omega
  rw [BitVec.toNat_add,BitVec.toNat_mul,quotient3_ok,quotient1_ok,limb3,limb1]
  change ((limbs z).f₃ / B₃ + ((limbs z).f₁ / B₁ * Q₃) % 2^64) % 2^64=_
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound),
      Nat.add_comm,Nat.mod_eq_of_lt bound]
  rfl
theorem fourth {s : MachineState} {z : BitVec 256}
    (c : Factors s) (x : s.getReg .x14 = z.extractLsb' 64 64)
    (y : s.getReg .x15 = z.extractLsb' 192 64) (pass : cuts (limbs z)) :
    ((next4 s).getReg .x12).toNat=gate (limbs z):=by
  change ((rv64_mulhu (s.getReg .x15) (s.getMem (word 0xfcd700)) >>> (33:Nat)) +
      (rv64_mulhu (s.getReg .x14) (s.getMem (word 0xfcd680)) >>> (35:Nat)) * 885862592#64).toNat=_
  rw [c.c1,c.c3,x,y]
  exact gate_word pass
def cutState (s : MachineState):=next4 (limbState s)
theorem top_cuts {s : MachineState} {z : BitVec 256}
    (pc : s.pc=0x1254) (sp : s.getReg .x2=word 0xfcc250)
    (a : s.getMem (word 0xfcc3f8) = z.extractLsb' 64 64)
    (b : s.getMem (word 0xfcc400) = z.extractLsb' 128 64)
    (c : s.getMem (word 0xfcc408) = z.extractLsb' 192 64)
    (d : Factors s) :
    CheckAt s (cutState s) (Flow.cutOK z) ∧
    (Flow.cutOK z→ ((cutState s).getReg .x12).toNat=gate (limbs z)) ∧
    (cutState s).getReg .x14 = z.extractLsb' 64 64 ∧
    (cutState s).getReg .x11 = z.extractLsb' 128 64 ∧
    (cutState s).getReg .x15 = z.extractLsb' 192 64 := by
  obtain ⟨h123,x,y,w⟩:=first_three pc sp a b c
  have fact : Factors (limbState s):=⟨d.c1,d.limit,d.ct,d.c3⟩
  have eq:=fourth fact x w
  have h4:=guard4_steps (limbState s) rfl sp (by change (11:Word) ≠ 0; decide)
  refine ⟨?_,?_,x,y,w⟩
  · have ok (pass : cuts (limbs z)) :
        CheckAt (limbState s) (cutState s) (gate (limbs z) < K*T):=by
      apply h4.iff
      change ((cutState s).getReg .x12).toNat ≤ (s.getMem (word 0xfcd690)).toNat ↔ _
      rw [d.limit]
      unfold cutState
      rw [eq pass]
      exact (Nat.lt_succ_iff).symm
    apply (h123.seq ok).iff
    simp only [cuts,limbs,Flow.cutOK,and_assoc]
  intro p
  exact eq ⟨p.1,p.2.1,p.2.2.1⟩
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
attribute [local irreducible] verifyImage
open A156.KG.Chain
def joinedLo (x g : Word) : Word:=x*121248#64 + g - quotientT g*121248#64
def overflow (lo p : Word) : Word:=if lo.ult p then 1 else 0
def joinedHi (x y g : Word) : Word :=
 rv64_mulhu x 121248#64 + y*121248#64 + overflow (joinedLo x g) (x*121248#64)
theorem lower_add (x g : Word) (valid : g.toNat < K*T) :
   joinedLo x g=x*121248#64 + word (g.toNat%T):=by
 have eq : g=word (g.toNat%T) + quotientT g*121248#64:=by
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.toNat_add,BitVec.toNat_mul,quotientT_ok g valid,word,BitVec.toNat_ofNat]
   change g.toNat=(g.toNat%T%2^64 + g.toNat/T*T%2^64)%2^64
   have a:=g.isLt
   have b:=Nat.mod_add_div g.toNat T
   have c : g.toNat % T < 2^64:=lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
   have d : g.toNat/T*T < 2^64:=Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) a
   rw [Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mul_comm,b,Nat.mod_eq_of_lt a]
 rw [joinedLo,BitVec.sub_eq_iff_eq_add,BitVec.add_assoc]
 exact congrArg (x*121248#64 + ·) eq
theorem carry_bit (p q : Word) :
   (p+q).toNat + 2^64*(overflow (p+q) p).toNat=p.toNat + q.toNat:=by
 have a:=p.isLt
 have b:=q.isLt
 unfold overflow
 split
 · next h =>
   rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_add] at h
   rw [BitVec.toNat_add,show (1:Word).toNat=1 by rfl]
   omega
 next h =>
   rw [BitVec.ult_iff_toNat_lt,BitVec.toNat_add] at h
   rw [BitVec.toNat_add,show (0:Word).toNat=0 by rfl]
   omega
theorem upper_add (x y g : Word) (bound : y.toNat < 2^28) :
   (joinedHi x y g).toNat =
     (x.toNat*T)/2^64 + y.toNat*T + (overflow (joinedLo x g) (x*121248#64)).toNat:=by
 have bits : (overflow (joinedLo x g) (x*121248#64)).toNat ≤ 1:=by
   unfold overflow;split <;> decide
 have fact : x.toNat*T/2^64 < T:=by
   exact (Nat.div_lt_iff_lt_mul (by decide : 0<2^64)).mpr
     ((Nat.mul_lt_mul_of_pos_right x.isLt (by decide : 0<T)).trans_eq (Nat.mul_comm _ _))
 rw [joinedHi,BitVec.toNat_add,BitVec.toNat_add,mulhu_toNat,BitVec.toNat_mul,
     show (121248#64).toNat=T by rfl]
 generalize (overflow (joinedLo x g) (x*121248#64)).toNat=c at bits ⊢
 generalize x.toNat*T/2^64=q at fact ⊢
 simp only [T] at fact ⊢
 omega
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
attribute [local irreducible] verifyImage
theorem joined_value (x y g : Word) (bound : y.toNat < 2^28) (valid : g.toNat < K*T) :
   (joinedLo x g).toNat + 2^64*(joinedHi x y g).toNat =
     (x.toNat + 2^64*y.toNat)*T + g.toNat%T:=by
 rw [upper_add _ _ _ bound,lower_add _ _ valid]
 have one:=carry_bit (x*121248#64) (word (g.toNat%T))
 generalize (overflow (x*121248#64 + word (g.toNat%T)) (x*121248#64)).toNat=c at one ⊢
 generalize (x*121248#64 + word (g.toNat%T)).toNat=lo at one ⊢
 have small : g.toNat%T < 2^64:=lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
 rw [BitVec.toNat_mul,show (121248#64).toNat = T by rfl,word,BitVec.toNat_ofNat,
     Nat.mod_eq_of_lt small] at one
 have two:=Nat.mod_add_div (x.toNat*T) (2^64)
 simp only [T] at one two ⊢
 omega
theorem shift_gate (a b : Word) :
  (b >>> (38:Nat)).toNat ≤ 74 ↔ a.toNat + 2^64*b.toNat < 150*2^101:=by
 rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
 have:=a.isLt
 omega
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling
attribute [local irreducible] verifyImage
def lowWord (s : MachineState):=s.getMem (word 0xfcd300)
def highWord (s : MachineState):=s.getMem (word 0xfcd308)
def rawLo (x g C : Word) :=
 x*121248#64 + g - (rv64_mulhu g C >>> (8:Nat))*121248#64
def rawHi (x y g C : Word) :=
 rv64_mulhu x 121248#64 + y*121248#64 + overflow (rawLo x g C) (x*121248#64)
theorem fifth_pair {s : MachineState} (base : s.getReg .x8=word 0xfcc450)
    (d : Factors s) :
    (next5 s).getReg .x16=joinedLo (lowWord s) (s.getReg .x12) ∧
    (next5 s).getReg .x17=joinedHi (lowWord s) (highWord s) (s.getReg .x12):=by
  change rawLo (s.getMem (s.getReg .x8 + 3760#64)) (s.getReg .x12) (s.getMem (word 0xfcd6b0))=_
    ∧ rawHi (s.getMem (s.getReg .x8 + 3760#64)) (s.getMem (s.getReg .x8 + 3768#64))
        (s.getReg .x12) (s.getMem (word 0xfcd6b0))=_
  rw [base,d.ct]
  exact ⟨rfl,rfl⟩
def pairValue (s : MachineState) :=
 (s.getReg .x16).toNat + 2^64*(s.getReg .x17).toNat
theorem fifth_value {s : MachineState} (base : s.getReg .x8=word 0xfcc450)
    (d : Factors s) (bound : (highWord s).toNat < 2^28)
    (valid : (s.getReg .x12).toNat < K*T) :
    pairValue (next5 s) =
        ((lowWord s).toNat + 2^64*(highWord s).toNat)*T + (s.getReg .x12).toNat%T:=by
  obtain ⟨a,b⟩:=fifth_pair base d
  rw [pairValue,a,b]
  exact joined_value _ _ _ bound valid
theorem fifth_iff (s : MachineState) :
  compare5 s ↔ pairValue (next5 s) < 150*2^101:=by
 exact shift_gate ((next5 s).getReg .x16) ((next5 s).getReg .x17)
end A156.VerifyWalk
end
section
namespace A156.KG.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Flow A156.Sampling
def remWord (x : Word) :=
 (wordResult .sub (x.truncate 32) ((q156 x * 150).truncate 32)).signExtend 64
theorem sign_small (y : Word) (h : y.toNat < 150) :
  (y.setWidth 32).signExtend 64=y:=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
   Nat.mod_eq_of_lt (by omega : y.toNat < 2^32)]
 rw [decide_eq_false (by omega : ¬ 2^(32-1) ≤ y.toNat)]
 simp only [Bool.false_eq_true,if_false,Nat.add_zero]
 exact Nat.mod_eq_of_lt y.isLt
theorem sub_word (x y : Word) : wordResult .sub (x.truncate 32) (y.truncate 32) =
  (x-y).setWidth 32:=by
 change x.setWidth 32 - y.setWidth 32=_
 rw [BitVec.sub_eq_iff_eq_add,← BitVec.setWidth_add _ _ (by decide)]
 rw [BitVec.sub_add_cancel]
theorem rem_word (x : Word) : remWord x=rem156 x:=by
 rw [remWord,sub_word]
 exact sign_small (rem156 x) (by rw [remainder];exact Nat.mod_lt _ (by decide))
def hi121 (y z : Word) :=
 ((y <<< (7:Nat)) >>> (7:Nat)) ||| (rem156 z <<< (57:Nat))
def hi120 (y z : Word) :=
 ((y <<< (8:Nat)) >>> (8:Nat)) ||| (remWord z <<< (56:Nat))
theorem mid121 (y z : Word) : (hi121 y z).toNat =
  y.toNat%2^57 + z.toNat%150%2^7 * 2^57:=by
 have low : ((y <<< (7:Nat)) >>> (7:Nat)).toNat=y.toNat % 2^57:=by
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  omega
 have high : (rem156 z <<< (57:Nat)).toNat=(z.toNat%150%2^7) <<< (57:Nat):=by
  rw [BitVec.toNat_shiftLeft,remainder,Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  omega
 rw [hi121,BitVec.toNat_or,low,high,Nat.or_comm,
  ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide : 0<2^57)),
  Nat.shiftLeft_eq,Nat.add_comm]
theorem mid120 (y z : Word) : (hi120 y z).toNat =
  y.toNat%2^56 + z.toNat%150 * 2^56:=by
 have low : ((y <<< (8:Nat)) >>> (8:Nat)).toNat=y.toNat % 2^56:=by
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  omega
 have high : (rem156 z <<< (56:Nat)).toNat=(z.toNat%150) <<< (56:Nat):=by
  rw [BitVec.toNat_shiftLeft,remainder,Nat.shiftLeft_eq]
  omega
 rw [hi120,rem_word,BitVec.toNat_or,low,high,Nat.or_comm,
  ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide : 0<2^56)),
  Nat.shiftLeft_eq,Nat.add_comm]
theorem words_of_eq (a : Node) (x y z : Word)
  (h : x.toNat + 2^64*y.toNat + 2^128*z.toNat=a.toNat) :
  x = a.extractLsb' 0 64 ∧ y = a.extractLsb' 64 64 ∧ z = a.extractLsb' 128 64 := by
 have hx:=x.isLt
 have hy:=y.isLt
 have hz:=z.isLt
 refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow] <;> omega
theorem two_limbs (v p q : Nat) (hq : q ∣ p) :
  v%p + p*((v/p%p)%q)=v%(p*q):=by
 have h:=Nat.mod_add_div (v%(p*q)) p
 rw [Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p q)] at h
 rw [Nat.mod_mod_of_dvd _ hq]
 exact h
theorem hi_sum (a b c : Nat) (hc : c<150) (ab : a + 2^64*b < 2^121) :
  a + 2^64*(b+c%2^7*2^57) + 2^128*(c/2^7)=(a+2^64*b+c*2^121)%2^129:=by
 rw [Nat.mod_eq_of_lt (by omega : a+2^64*b+c*2^121 < 2^129)]
 have h:=Nat.mod_add_div c (2^7)
 omega
theorem lo_sum (a b c : Nat) (hc : c<150) (ab : a + 2^64*b < 2^120) :
  a + 2^64*(b+c*2^56) + 2^128*0=(a+2^64*b+c*2^120)%2^129:=by
 rw [Nat.mod_eq_of_lt (by omega : a+2^64*b+c*2^120 < 2^129)]
 omega
theorem project121 (a : Answer) :
  a.extractLsb' 0 64 = (project 121 a).extractLsb' 0 64 ∧
  hi121 (a.extractLsb' 64 64) (a.extractLsb' 128 64) = (project 121 a).extractLsb' 64 64 ∧
  rem156 (a.extractLsb' 128 64) >>> (7:Nat) = (project 121 a).extractLsb' 128 64 := by
 apply words_of_eq
 simp only [mid121,BitVec.toNat_ushiftRight,remainder,BitVec.extractLsb'_toNat,
  Nat.shiftRight_eq_div_pow,project,BitVec.toNat_ofNat,Nat.pow_zero,Nat.div_one]
 have e : a.toNat%2^64+2^64*((a.toNat/2^64%2^64)%2^57)=a.toNat%2^121 :=
  two_limbs _ _ _ (by exact ⟨128,by decide⟩)
 rw [← e]
 apply hi_sum _ _ _ (Nat.mod_lt _ (by decide))
 rw [e]
 exact Nat.mod_lt _ (by decide)
theorem project120 (a : Answer) :
  a.extractLsb' 0 64 = (project 120 a).extractLsb' 0 64 ∧
  hi120 (a.extractLsb' 64 64) (a.extractLsb' 128 64) = (project 120 a).extractLsb' 64 64 ∧
  (0:Word) = (project 120 a).extractLsb' 128 64 := by
 apply words_of_eq
 simp only [mid120,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,project,
  BitVec.toNat_ofNat,show (0:Word).toNat=0 by rfl,Nat.pow_zero,Nat.div_one]
 have e : a.toNat%2^64+2^64*((a.toNat/2^64%2^64)%2^56)=a.toNat%2^120 :=
  two_limbs _ _ _ (by exact ⟨256,by decide⟩)
 rw [← e]
 apply lo_sum _ _ _ (Nat.mod_lt _ (by decide))
 rw [e]
 exact Nat.mod_lt _ (by decide)
end A156.KG.Chain
end
section
namespace A156.Clock.Local.Split
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Tag | outside | enter | front | seed | lower | subL | cmpL | sum | halve |
 choose | upper | restore | subH | cmpH
deriving DecidableEq,Repr
def mark (p : Word) : Tag :=
 let n:=p.toNat
 if p=0x2748 then .enter
 else if p=0x28f8 then .seed
 else if 0x2748 < n∧n < 0x28f8 then .front
 else if n=0x28fc then .lower
 else if n=0x2900 then .subL
 else if n=0x2904 then .cmpL
 else if n=0x2908 then .sum
 else if n=0x290c then .halve
 else if 0x2910 ≤ n∧n ≤ 0x2934 then .choose
 else if n=0x2938 then .upper
 else if n=0x293c then .restore
 else if n=0x2940 then .subH
 else if n=0x2944 then .cmpH
 else .outside
def rule : Tag→ Rule Tag
| .outside => .pass [] [.outside,.enter]
| .enter => .pass [] [.front]
| .front => .pass [] [.front,.seed,.outside]
| .seed => .pass [.x17,.x15,.x31] [.sum]
| .lower => .alu .x17 .add (.reg .x12) (.imm 0) .subL
| .subL => .alu .x5 (.w .sub) (.reg .x15) (.reg .x12) .cmpL
| .cmpL => .branch .geu .x31 .x5 .outside .sum
| .sum => .alu .x12 .add (.reg .x15) (.reg .x17) .halve
| .halve => .alu .x12 (.w .srl) (.reg .x12) (.imm 1) .choose
| .choose => .pass [.x17,.x15,.x31,.x12] [.choose,.lower,.upper]
| .upper => .alu .x15 .add (.reg .x12) (.imm 0) .restore
| .restore => .pass [.x17,.x15,.x31] [.subH]
| .subH => .alu .x5 (.w .sub) (.reg .x15) (.reg .x17) .cmpH
| .cmpH => .branch .ltu .x31 .x5 .sum .outside
def plan : Plan Tag:=⟨mark,rule⟩
end A156.Clock.Local.Split
end
section
namespace A156.Clock.Local.Split
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Local.Split
end
section
namespace A156.Clock.Local.Split
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
variable {a b k : Nat}
def Window (lo hi ticks : Nat):=hi ≤ 512∧lo+2 ≤ hi∧hi-lo ≤ 2^ticks
def Narrow (lo hi ticks : Nat) :=
 hi ≤ 512∧lo < hi∧0 < ticks∧hi-lo ≤ 2^(ticks-1)
theorem narrow (h : Window a b k) :
  Narrow ((b+a)/2) b k∧Narrow a ((b+a)/2) k:=by
 unfold Window at h
 cases k with
 | zero=>simp only [pow_zero] at h; omega
 | succ k =>
  rw [pow_succ] at h
  simp only [Narrow,Nat.add_sub_cancel]
  omega
theorem trunc (n : Nat) : (word n).truncate 32=BitVec.ofNat 32 n :=
 BitVec.setWidth_ofNat_of_le (by decide) n
theorem extend (n : Nat) (h : n ≤ 512) : (BitVec.ofNat 32 n).signExtend 64=word n:=by
 have hn : n < 2^32:=by omega
 have hm : (BitVec.ofNat 32 n).msb=false:=by
  rw [BitVec.msb_eq_false_iff_two_mul_lt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
  omega
 rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
 exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) hn
theorem subword (h : Narrow a b k) :
  BinOp.eval (.w .sub) (word b) (word a)=word (b-a):=by
 unfold Narrow at h
 rw [BinOp.eval,trunc,trunc,wordResult,
  BitVec.ofNat_sub_ofNat_of_le b a (by omega) (by omega)]
 exact extend _ (by omega)
theorem shift (n : Nat) (h : n ≤ 1024) :
  BinOp.eval (.w .srl) (word n) 1=word (n/2):=by
 have hn : n < 2^32:=by omega
 have ht : n/2 < 2^32:=by omega
 have base : BitVec.ofNat 32 n >>> 1=BitVec.ofNat 32 (n/2):=by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,
   Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht]
 rw [BinOp.eval,trunc,wordResult]
 change (BitVec.ofNat 32 n >>> 1).signExtend 64=_
 rw [base]
 exact extend _ (by omega)
theorem cmp (h : Narrow a b k) :
  CmpOp.ltu.eval 1 (word (b-a))=decide (1 < b-a):=by
 unfold Narrow at h
 change decide ((1 : Word).toNat < (word (b-a)).toNat)=_
 unfold word
 rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show b-a < 2^64 by omega)]
 rfl
end A156.Clock.Local.Split
end
section
namespace A156.Clock.Local.Split
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
def Seed (s : MachineState) :=
 s.getReg .x17=0∧s.getReg .x31=1 ∧
 2 ≤ (s.getReg .x15).toNat∧(s.getReg .x15).toNat ≤ 512
def slab : Slice plan where
 outside := .outside
 enter := .enter
 need q _ s:=q = .seed→ Seed s
 at_entry pc:=by simp [plan,mark,ite_eq_iff]
 at_branch:=by decide +kernel
 reads s l obs:=by
  intro he
  simp [plan,mark,ite_eq_iff] at he
  exact obs.split he.2
def site (b : Bool):=if b then Tag.cmpH else .cmpL
def price (b : Bool):=if b then 0x2944 else 0x2904
def pol (b : Bool):=slab.policy (site b) (fun _=>9)
def Frame (s : MachineState) (lo hi : Nat) :=
 s.getReg .x17=word lo∧s.getReg .x15=word hi∧s.getReg .x31=1
def History (s : MachineState) (k : Nat) :=
 ∃ a b,Narrow a b k∧Frame s a b∧s.getReg .x5=word (b-a)
def inv (q : Tag) (_l : Nat) (s : MachineState) (k : Nat) :=
 match q with
 | .outside | .enter=>k=0
 | .front | .seed=>k=9
 | .sum => ∃ a b,Window a b k∧Frame s a b
 | .halve => ∃ a b,Window a b k∧Frame s a b∧s.getReg .x12=word (b+a)
 | .choose | .lower | .upper => ∃ a b,Window a b k∧Frame s a b ∧
   s.getReg .x12=word ((b+a)/2)
 | .subL => ∃ a b,Narrow a b k∧Frame s a b∧s.getReg .x12=word a
 | .restore | .subH => ∃ a b,Narrow a b k∧Frame s a b
 | .cmpL | .cmpH=>History s k
variable {d : Bool} {s t : MachineState} {a b l k : Nat} {q r : Tag}
theorem Frame.keep (h : Frame s a b)
  (up : ∀ z,z=Reg.x17∨z=Reg.x15∨z=Reg.x31→ t.getReg z=s.getReg z) :
  Frame t a b :=
 ⟨(up _ (.inl rfl)).trans h.1,(up _ (.inr (.inl rfl))).trans h.2.1,
  (up _ (.inr (.inr rfl))).trans h.2.2⟩
theorem paid (h : inv q l s k) (_ : (pol d).require q l s) :
   (pol d).debit q l ≤ k + (pol d).refill q l:=by
 apply Nat.le_add_right_of_le
 change hit (site d) q ≤ k
 by_cases he : q=site d
 · subst q
   have good : History s k:=by cases d <;> exact h
   obtain ⟨a,b,ok,_⟩:=good
   simp only [hit,if_true]; exact ok.2.2.1
 simp [hit,he]
theorem advance (st : History s k) (up : ∀ z,t.getReg z=s.getReg z)
   (dst : r=if CmpOp.ltu.eval (s.getReg .x31) (s.getReg .x5) then .sum else .outside)
   (d : Bool) (q : Tag) (l : Nat) :
   ∃ k', inv r ((pol d).move q l s) t k' ∧
     (pol d).debit q l + k' ≤ k + (pol d).refill q l := by
 obtain ⟨a,b,ok,st,hx⟩:=st
 have cost : (pol d).debit q l ≤ 1:=by
   change hit (site d) q ≤ 1
   unfold hit
   split <;> decide
 rw [st.2.2,hx,cmp ok] at dst
 simp only [decide_eq_true_eq] at dst
 obtain ⟨hb,_,hk,gap⟩:=ok
 split at dst
 · subst r
   exact ⟨k-1,⟨a,b,⟨hb,by omega,gap⟩,st.keep (fun z _=>up z)⟩,by omega⟩
 subst r
 exact ⟨0,rfl,by omega⟩
end A156.Clock.Local.Split
end
section
namespace A156.Clock.Local.Split
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
variable {d : Bool} {s t : MachineState} {l k : Nat} {q r : Tag}
theorem next (h : inv q l s k) (read : (pol d).require q l s)
   (act : (plan.rule q).holds s t r) :
   ∃ k', inv r ((pol d).move q l s) t k' ∧
     (pol d).debit q l + k' ≤ k + (pol d).refill q l := by
 cases q
 all_goals simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case outside =>
   rcases act.1 with rfl|rfl <;> exact ⟨0,rfl,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case enter =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨9,rfl,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case front =>
   change k=9 at h
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,h,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
   · exact ⟨k,h,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
   exact ⟨0,rfl,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case seed =>
   obtain ⟨rfl,up⟩:=act
   change k=9 at h
   subst k
   obtain ⟨z,o,lo,hi⟩:=read rfl
   have st : Frame s 0 (s.getReg .x15).toNat:=by
     refine ⟨z,?_,o⟩
     simp [word]
   exact ⟨9,⟨0,_,⟨hi,lo,by simpa using hi⟩,st.keep up⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case sum =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st⟩:=h
   have st' : Frame t a b := ⟨(up _).trans st.1, (up _).trans st.2.1, (up _).trans st.2.2⟩
   refine ⟨k,⟨a,b,ok,st',?_⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
   rw [up,if_pos rfl,Src.eval,Src.eval,st.1,st.2.1]
   exact BitVec.ofNat_add_ofNat b a
 case halve =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st,sm⟩:=h
   have st' : Frame t a b := ⟨(up _).trans st.1, (up _).trans st.2.1, (up _).trans st.2.2⟩
   refine ⟨k,⟨a,b,ok,st',?_⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
   rw [up,if_pos rfl,Src.eval,sm]
   unfold Window at ok
   exact shift _ (by omega)
 case choose =>
   obtain ⟨a,b,ok,st,mid⟩:=h
   obtain ⟨dst,up⟩:=act
   have st' : Frame t a b := st.keep (by
     intro z hz
     exact up z (by rcases hz with rfl|rfl|rfl <;> simp))
   have mid' := (up _ (.inr (.inr (.inr rfl)))).trans mid
   rcases dst with rfl|rfl|rfl <;> exact ⟨k,⟨a,b,ok,st',mid'⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case lower =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st,mid⟩:=h
   have lo : t.getReg .x17=word ((b+a)/2):=by
     rw [up,if_pos rfl]
     change s.getReg .x12 + 0=_
     rw [add_zero,mid]
   have st' : Frame t ((b+a)/2) b :=
     ⟨lo,(up _).trans st.2.1,(up _).trans st.2.2⟩
   exact ⟨k,⟨_,b,(narrow ok).1,st',(up _).trans mid⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case upper =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st,mid⟩:=h
   have hi : t.getReg .x15=word ((b+a)/2):=by
     rw [up,if_pos rfl]
     change s.getReg .x12 + 0=_
     rw [add_zero,mid]
   have st' : Frame t a ((b+a)/2) :=
     ⟨(up _).trans st.1,hi,(up _).trans st.2.2⟩
   exact ⟨k,⟨a,_,(narrow ok).2,st'⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case restore =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st⟩:=h
   exact ⟨k,⟨a,b,ok,st.keep up⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
 case subL =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st,mid⟩:=h
   have st' : Frame t a b := ⟨(up _).trans st.1, (up _).trans st.2.1, (up _).trans st.2.2⟩
   refine ⟨k,⟨a,b,ok,st',?_⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
   rw [up,if_pos rfl,Src.eval,Src.eval,st.2.1,mid]
   exact subword ok
 case subH =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨a,b,ok,st⟩:=h
   have st' : Frame t a b := ⟨(up _).trans st.1, (up _).trans st.2.1, (up _).trans st.2.2⟩
   refine ⟨k,⟨a,b,ok,st',?_⟩,by cases d <;> simp [pol,Slice.policy,slab,site,hit]⟩
   rw [up,if_pos rfl,Src.eval,Src.eval,st.2.1,st.1]
   exact subword ok
 case cmpL =>
   obtain ⟨dst,up⟩:=act
   refine advance h up ?_ d .cmpL l
   rw [dst,CmpOp.eval,CmpOp.eval]
   cases (s.getReg .x31).ult (s.getReg .x5) <;> rfl
 case cmpH=>exact advance h act.2 act.1 d .cmpH l
def balance (d : Bool) : Balance (pol d):=⟨inv,paid,next⟩
theorem bound (d : Bool) {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s) :
    (seen h im n s).count (price d) ≤ 36:=by
  refine slab.bound (site d) (fun _=>9) _ ?_ checked (balance d) code h n s pc obs ?_
  · cases d <;> decide +kernel
  rfl
end A156.Clock.Local.Split
end
section
namespace A156.Clock.Local.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Tag | outside | enter | front | seed | body | dec | rest | test
deriving DecidableEq,Repr
def mark (p : Word) : Tag :=
 if p=0x2748 then .enter
 else if p=0x30cc then .seed
 else if 0x2748 < p.toNat∧p.toNat < 0x30cc  ∨ 0x3b0c ≤ p.toNat ∧ p.toNat < 0x4000 then .front
 else if p.toNat=0x3178 then .dec
 else if p.toNat=0x3184 then .test
 else if 0x3178 < p.toNat∧p.toNat < 0x3184 then .rest
 else if 0x30cc < p.toNat∧p.toNat < 0x3248 then .body
 else .outside
def rule : Tag→ Rule Tag
| .outside => .pass [] [.outside,.enter]
| .enter => .pass [] [.front]
| .front => .pass [] [.front,.seed,.outside]
| .seed => .pass [.x9] [.body]
| .body => .pass [.x9] [.body,.dec]
| .dec => .alu .x9 .add (.reg .x9) (.imm (-1)) .rest
| .rest => .pass [.x9] [.rest,.test]
| .test => .branch .eq .x9 .x0 .outside .body
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Local.Tree
end
section
namespace A156.Clock.Local.Tree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
def fee (l):=height l - 2
def slab : Slice plan where
 outside := .outside
 enter := .enter
 need q l s:=q = .seed→ 1 ≤ (s.getReg .x9).toNat∧(s.getReg .x9).toNat ≤ fee l
 at_entry pc:=by simp [plan,mark,ite_eq_iff]
 at_branch:=by decide +kernel
 reads s l obs:=by
  intro he
  simp [plan,mark,ite_eq_iff] at he
  exact obs.tree he.2
def pol:=slab.policy .test fee
def inv (q : Tag) (l : Nat) (s : MachineState) (k : Nat) :=
 match q with
 | .outside | .enter=>k=0
 | .front | .seed=>k=fee l
 | .body | .dec => ∃ j,j < 8∧k=j+1∧s.getReg .x9=word (j+1)
 | .rest | .test => ∃ j,j < 8∧k=j+1∧s.getReg .x9=word j
variable {s t : MachineState} {l k : Nat} {q r : Tag}
theorem paid (h : inv q l s k) (_ : pol.require q l s) :
   pol.debit q l ≤ k + pol.refill q l:=by
 apply Nat.le_add_right_of_le
 change hit .test q ≤ k
 by_cases he : q = .test
 · subst q
   obtain ⟨j,_,rfl,_⟩:=h
   exact Nat.succ_le_succ (Nat.zero_le j)
 simp [hit,he]
theorem arithmetic : ∀ j : Fin 8,word (j.val+1) + (-1)=word j.val ∧
  CmpOp.eq.eval (word j.val) 0=decide (j.val=0):=by decide +kernel
theorem next (h : inv q l s k) (read : pol.require q l s)
   (act : (plan.rule q).holds s t r) :
   ∃ k', inv r (pol.move q l s) t k' ∧ pol.debit q l + k' ≤ k + pol.refill q l := by
 cases q <;> simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case outside =>
   rcases act.1 with rfl|rfl <;> exact ⟨0,rfl,by simp [pol,Slice.policy,slab,hit]⟩
 case enter =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨fee l,rfl,by simp [pol,Slice.policy,slab,hit]⟩
 case front =>
   change k=fee l at h
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,h,by simp [pol,Slice.policy,slab,hit]⟩
   · exact ⟨k,h,by simp [pol,Slice.policy,slab,hit]⟩
   exact ⟨0,rfl,by simp [pol,Slice.policy,slab,hit]⟩
 case seed =>
   obtain ⟨rfl,up⟩:=act
   obtain ⟨lo,hi⟩:=read rfl
   change k=fee l at h
   have lim : fee l ≤ 8:=by unfold fee height; split <;> decide
   have z : t.getReg .x9=word (s.getReg .x9).toNat:=by rw [up _ rfl]; simp [word]
   have step : (s.getReg .x9).toNat - 1 + 1=(s.getReg .x9).toNat:=by omega
   exact ⟨(s.getReg .x9).toNat,⟨(s.getReg .x9).toNat - 1,by omega,step.symm,by rw [step]; exact z⟩,
     by simpa [pol,Slice.policy,slab,hit,h] using hi⟩
 case body =>
   obtain ⟨j,hj,hk,hs⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;>
     exact ⟨k,⟨j,hj,hk,(up _ rfl).trans hs⟩,by simp [pol,Slice.policy,slab,hit]⟩
 case dec =>
   obtain ⟨j,hj,hk,hs⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨j,hj,hk,?_⟩,by simp [pol,Slice.policy,slab,hit]⟩
   rw [up,if_pos rfl,Src.eval,hs]
   exact (arithmetic ⟨j,hj⟩).1
 case rest =>
   obtain ⟨j,hj,hk,hs⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;>
     exact ⟨k,⟨j,hj,hk,(up _ rfl).trans hs⟩,by simp [pol,Slice.policy,slab,hit]⟩
 case test =>
   obtain ⟨j,hj,hk,hs⟩:=h
   obtain ⟨dst,up⟩:=act
   have cmp : CmpOp.eq.eval (word j) 0=decide (j=0):=(arithmetic ⟨j,hj⟩).2
   rw [hs,show s.getReg Reg.x0=0 from rfl,cmp] at dst
   refine ⟨j,?_,by simp [pol,Slice.policy,slab,hit,hk,Nat.add_comm]⟩
   cases j with
   | zero =>
     change r = .outside at dst
     subst r
     rfl
   | succ j =>
     change r = .body at dst
     subst r
     exact ⟨j,by omega,rfl,(up _).trans hs⟩
def bal : Balance pol:=⟨inv,paid,next⟩
theorem bound {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s) :
    (seen h im n s).count 0x3184 ≤ 29:=by
  exact slab.bound .test fee 0x3184 rfl checked bal code h n s pc obs rfl
end A156.Clock.Local.Tree
end
section
namespace A156.Clock.Local.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Tag | before | init | live | inc | rest | test | after
deriving DecidableEq,Repr
def mark (p : Word) : Tag :=
 let a:=p.toNat
 if p=0x260c then .test
 else if a=0x2528 then .init
 else if a=0x25bc then .inc
 else if 0x25bc < a∧a < 0x260c then .rest
 else if 0x2528 < a∧a ≤ 0x26b8 then .live
 else if a=0x1000∨a=0x1004∨0x1010 ≤ a∧a < 0x1070 ∨
      0x10b4 ≤ a∧a < 0x2458∨0x251c ≤ a∧a < 0x2528∨0x34fc ≤ a∧a ≤ 0x3b08
      then .before
 else .after
def rule : Tag→ Rule Tag
| .before => .pass [] [.before,.init,.after]
| .init => .alu .x8 .add (.reg .x0) (.imm 0) .live
| .live => .pass [.x8] [.live,.inc]
| .inc => .alu .x8 .add (.reg .x8) (.imm 1) .rest
| .rest => .pass [.x8] [.rest,.test]
| .test => .branch .geu .x8 .x15 .after .live
| .after => .pass [] [.after]
def plan : Plan Tag:=⟨mark,rule⟩
theorem checked : Scale.scan plan 4096 verifyImage.code=true:=by decide +kernel
end A156.Clock.Local.Owner
end
section
namespace A156.Clock.Local.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
def policy : Policy plan where
 require q _ s:=q = .test→ (s.getReg .x15).toNat ≤ 5
 move _ l s:=follow l s
 debit q _:=hit .test q
 refill _ _:=0
theorem sound : Sound policy (observe 0x260c) zero:=by
 constructor
 intro s l obs
 refine ⟨fun he=>obs.owner ?_,rfl,observe_at (p:=plan) (tag:=.test) rfl s l,le_rfl⟩
 simpa [plan,mark,ite_eq_iff] using he
def inv (q : Tag) (_ : Nat) (s : MachineState) (k : Nat) :=
 match q with
 | .before | .init=>k=5
 | .live | .inc => ∃ j,j < 5∧s.getReg .x8=word j∧k+j=5
 | .rest | .test => ∃ j,j < 5∧s.getReg .x8=word (j+1)∧k+j=5
 | .after=>k=0
variable {s t : MachineState} {l k : Nat} {q r : Tag}
theorem paid (h : inv q l s k) (_ : policy.require q l s) :
   policy.debit q l ≤ k + policy.refill q l:=by
 by_cases he : q = .test
 · subst q
   obtain ⟨j,hj,_,hk⟩:=h
   change 1 ≤ k + 0
   omega
 simp [policy,hit,he]
theorem arithmetic : ∀ j : Fin 5,word j.val + 1=word (j.val + 1) ∧
 (word (j.val + 1)).toNat=j.val + 1:=by decide +kernel
theorem next (h : inv q l s k) (read : policy.require q l s)
   (act : (plan.rule q).holds s t r) :
   ∃ k', inv r (policy.move q l s) t k' ∧ policy.debit q l + k' ≤ k + policy.refill q l := by
 cases q <;> simp only [plan,rule,Rule.holds,List.mem_cons,List.not_mem_nil,or_false] at act
 case before =>
   change k=5 at h
   rcases act.1 with rfl|rfl|rfl
   · exact ⟨k,h,by simp [policy,hit]⟩
   · exact ⟨k,h,by simp [policy,hit]⟩
   exact ⟨0,rfl,by simp [policy,hit]⟩
 case init =>
   change k=5 at h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨0,by decide,?_,h⟩,by simp [policy,hit]⟩
   rw [up,if_pos rfl]
   rfl
 case live =>
   obtain ⟨j,hj,he,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;> exact ⟨k,⟨j,hj,(up _ rfl).trans he,hk⟩,by simp [policy,hit]⟩
 case inc =>
   obtain ⟨j,hj,he,hk⟩:=h
   obtain ⟨rfl,up⟩:=act
   refine ⟨k,⟨j,hj,?_,hk⟩,by simp [policy,hit]⟩
   rw [up,if_pos rfl,Src.eval,he]
   exact (arithmetic ⟨j,hj⟩).1
 case rest =>
   obtain ⟨j,hj,he,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   rcases dst with rfl|rfl <;> exact ⟨k,⟨j,hj,(up _ rfl).trans he,hk⟩,by simp [policy,hit]⟩
 case test =>
   obtain ⟨j,hj,he,hk⟩:=h
   obtain ⟨dst,up⟩:=act
   have bound:=read rfl
   have val : (word (j+1)).toNat=j+1:=(arithmetic ⟨j,hj⟩).2
   simp only [CmpOp.eval,BitVec.ult,he,Bool.not_eq_true',decide_eq_false_iff_not,
     not_lt,val] at dst
   split at dst
   · subst r
     exact ⟨0,rfl,by change 1+0 ≤ k+0; omega⟩
   next hn =>
     subst r
     exact ⟨k-1,⟨j+1,by omega,(up _).trans he,by omega⟩,by change 1+(k-1) ≤ k+0; omega⟩
 case after =>
   obtain ⟨rfl,_⟩:=act
   exact ⟨0,rfl,by simp [policy,hit]⟩
def balance : Balance policy:=⟨inv,paid,next⟩
theorem bound {im : Image} (code : im.code=verifyImage.code)
    (h : Hash) (n : Nat) (s : MachineState) (pc : s.pc=4096) (obs : Disciplined h im s) :
    (seen h im n s).count 0x260c ≤ 5:=by
  have price:=account code checked sound balance h n s pc obs 5 rfl
  simpa only [counted,no_pay,add_zero] using price
end A156.Clock.Local.Owner
end
section
namespace A156.Clock.Local.Unrank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.DirectMeter
open A156.Clock.Ratio ShrincsGolfCandidate.M167_2832.Machine.Rv
inductive Tag
| outside | enter | front | seed | dec | start | zeroD
| walk | inc | probe | cmp | pass | inner | tail | outer
deriving DecidableEq,Repr
def seed (side : Bool) : Nat:=if side then 0x2aa4 else 0x2a0c
def remReg (side : Bool) : Reg:=if side then .x17 else .x22
def widthReg (side : Bool) : Reg:=if side then .x1 else .x28
def digitReg (side : Bool) : Reg:=if side then .x11 else .x7
def roots (side : Bool) (l : Nat):=if side then right l else 11
def tag (k : Nat) : Tag :=
 if k=0x04 then .dec
 else if k=0x08 then .start
 else if k=0x0c then .zeroD
 else if k < 0x4c then .walk
 else if k=0x4c then .inc
 else if k=0x50 then .probe
 else if k=0x54 then .cmp
 else if k=0x58 then .pass
 else if k=0x5c then .inner
 else if k=0x80 then .outer
 else .tail
def mark (side : Bool) (pc : Word) : Tag :=
 let a:=pc.toNat
 if pc=0x2748 then .enter
 else if a=seed side then .seed
 else if 0x2748 < a∧a < seed side then .front
 else if seed side < a∧a ≤ seed side + 0x80 then tag (a - seed side)
 else .outside
def rule (side : Bool) : Tag→ Rule Tag
| .outside => .pass [] [.outside,.enter]
| .enter => .pass [] [.front]
| .front => .pass [] [.front,.seed,.outside]
| .seed=>if side then .pass [.x17,.x1] [.dec]
 else .alu .x22 .add (.reg .x18) (.imm 0) .dec
| .dec => .alu (remReg side) (.w .add) (.reg (remReg side)) (.imm (-1)) .start
| .start => .pass [remReg side,widthReg side] [.zeroD,.tail]
| .zeroD => .alu (digitReg side) .add (.reg .x0) (.imm 0) .walk
| .walk => .pass [remReg side,widthReg side,digitReg side] [.walk,.inc,.tail]
| .inc => .alu (digitReg side) .add (.reg (digitReg side)) (.imm 1) .probe
| .probe => .pass [remReg side,widthReg side,digitReg side] [.cmp]
| .cmp => .branch .geu (digitReg side) (widthReg side) .tail .pass
| .pass => .pass [remReg side,widthReg side,digitReg side] [.inner]
| .inner => .pass [remReg side,widthReg side,digitReg side] [.walk,.tail]
| .tail => .pass [remReg side,widthReg side] [.tail,.outer,.outside]
| .outer => .branch .ne (remReg side) .x0 .dec .outside
def plan (side : Bool) : Plan Tag:=⟨mark side,rule side⟩
theorem left_scan : Scale.scan (plan false) 4096 verifyImage.code=true:=by decide +kernel
theorem right_scan : Scale.scan (plan true) 4096 verifyImage.code=true:=by decide +kernel
theorem checked (side : Bool) : Scale.scan (plan side) 4096 verifyImage.code=true:=by
 cases side
 · exact left_scan
 exact right_scan
end A156.Clock.Local.Unrank
end
