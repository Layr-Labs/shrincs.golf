import ShrincsGolfCandidate.V3.Compact2943.Recover
import ShrincsGolfCandidate.V3.Compact2943.VerifyDigest

namespace ShrincsGolfCandidate.V3.Compact2943.VerifyScan

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv RvCommon BgsCode Requests
open VerifyBlocks VerifyDigest
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Offset and query count on an arbitrary ordered oracle tape. -/
def scanOn (tape : Tape) (i : Nat) (m : Message) (r : Node) (base : Nat) :
    Nat → Nat → Nat × Nat
  | 0, j => (j, 0)
  | n+1, j =>
    if hmsgAccept (tape i (reqHMsg (base+j) r m)) then (j, 1)
    else
      let rest := scanOn tape (i+1) m r base n (j+1)
      (rest.1, 1+rest.2)

theorem constant (h : Hash) (i : Nat) (m : Message) (r : Node) (base fuel j : Nat) :
    BitVec.ofNat 3 (scanOn (fun _ => h) i m r base fuel j).1 =
        evalWithAnswerFn h (Recover.scan m r base fuel j) ∧
    (scanOn (fun _ => h) i m r base fuel j).2 = Table.calls h (Recover.scan m r base fuel j) := by
  induction fuel generalizing i j with
  | zero => simp [scanOn, Recover.scan]
  | succ n ih =>
    rw [Recover.scan, Table.calls_query_bind, evalWithAnswerFn_bind, scanOn]
    change _ = evalWithAnswerFn h (if hmsgAccept (h (reqHMsg (base+j) r m)) then _ else _) ∧ _
    cases e : hmsgAccept (h (reqHMsg (base+j) r m)) with
    | false =>
      obtain ⟨a,b⟩ := ih (i+1) (j+1)
      simp only [e, Bool.false_eq_true, if_false] at *
      exact ⟨a,by omega⟩
    | true => simp [e]

abbrev RegFrame (s t : MachineState) := ∀ g : Reg,
    g ∉ [.x5,.x10,.x11,.x12,.x13,.x14,.x25,.x27] → t.getReg g = s.getReg g
abbrev MemFrame (s t : MachineState) := ∀ a : Word,
    a ∉ [0x2000,0x2220,0x2228,0x2230,0x2238] → t.getMem a = s.getMem a

private def test (s : MachineState) := tryOffset.res.toState s
private def prepare (s : MachineState) := msgQuery.res.toState (test s)
private def hashed (s : MachineState) (digest : BitVec 256) := writeHash (prepare s) digest
private def checked (s : MachineState) (digest : BitVec 256) := answer.res.toState (hashed s digest)

private theorem testPC (s : MachineState) {m r base j} (st : Fixed s m r base j) (hj : j≤7) :
    (test s).pc = if j = 7 then 0x21f8 else 0x2180 := by
  change (if (s.getReg .x25 == s.getReg .x31) then _ else _) = _
  rw [st.idxR, st.stop]
  interval_cases j <;> rfl

private theorem preserved (s : MachineState) {m r base j} (st : Fixed s m r base j)
    (digest : BitVec 256) : RegFrame s (checked s digest) ∧ MemFrame s (checked s digest) := by
  constructor
  · intro g hg
    cases g <;> first | exact st.buf.symm | exact st.cmp0.symm | exact st.cmp2.symm | exact st.cmp3.symm | rfl | exact False.elim (hg (by decide))
  · intro a ha
    change (writeHash (prepare s) digest).getMem a = s.getMem a
    rw [writeHash_words _ _ 0x2220 rfl]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    split_ifs with h24 h16 h8 h0
    · exact False.elim (ha.2.2.2.2 (h24.trans (by decide)))
    · exact False.elim (ha.2.2.2.1 (h16.trans (by decide)))
    · exact False.elim (ha.2.2.1 (h8.trans (by decide)))
    · exact False.elim (ha.2.1 h0)
    · change (if a = 0x2000 then _ else s.getMem a) = s.getMem a
      rw [if_neg ha.1]

private theorem fixed_test {s : MachineState} {m r base j} (st : Fixed s m r base j) :
    Fixed (test s) m r base j := by
  rcases st with ⟨a,b,c,d,e,f,g,t,u,v,w,x,y,z⟩
  exact ⟨a,b,c,d,e,f,g,t,u,v,w,x,y,z⟩

private theorem trial (tape : Tape) (i : Nat) (s : MachineState) (m : Message)
    (r : Node) (base j : Nat) (st : Fixed s m r base j) (pc : s.pc=0x217c)
    (hj : j<7) (hb : base+j<2^25) :
    let digest := tape i (reqHMsg (base+j) r m)
    let t := checked s digest
    Trace VerifyImage.image tape i s 29 158 1 1 t ∧
      t.pc = (if hmsgAccept digest then 0x21f8 else 0x21f0) ∧
      t.getReg .x25 = BitVec.ofNat 64 j ∧ RegFrame s t ∧ MemFrame s t := by
  dsimp only
  let q := reqHMsg (base+j) r m
  let d := tape i q
  have testStep := tryOffset_steps s pc
  have testPC' : (test s).pc = 0x2180 := (testPC s st hj.le).trans (if_neg (by omega))
  have prepStep := msgQuery_steps (test s) testPC' st.buf
  have packet := msg_packet (test s) m r base j (fixed_test st) hb
  have gate : Trace VerifyImage.image tape i (prepare s) 1 130 1 1 (hashed s d) :=
    Trace.oneHash (by
      unfold fetch
      rw [show (msgQuery.res.toState (test s)).pc = 0x21a0 by rfl]
      rw [if_pos (by decide),show VerifyImage.image.code[(BitVec.toNat (0x21a0:Word) - 4096)/4]? = some 0x73#32 by decide]
      rfl) rfl (hashArguments_literal _ 64 0x2220 rfl rfl rfl (by decide))
      packet (by change 0 < 6; decide)
  have afterStep := answer_steps (hashed s d) rfl rfl st.cmp0 st.cmp2 st.cmp3
  have dec := accept (hashed s d) d
    (by rw [hashed,writeHash_words _ _ 0x2220 rfl]; rfl)
    (by rw [hashed,writeHash_words _ _ 0x2220 rfl]; rfl)
    (by rw [hashed,writeHash_words _ _ 0x2220 rfl]; rfl)
  exact ⟨.ordinary (testStep.trans prepStep) (gate.trans (.ofSteps afterStep)), dec, st.idxR,
    preserved s st d⟩

private theorem retry_regs (s : MachineState) : RegFrame s (retry.res.toState s) := by
  intro g hg
  cases g <;> first | rfl | exact False.elim (hg (by decide))

private theorem fixed_next {s t : MachineState} {m r base j} (st : Fixed s m r base j)
    (ix : t.getReg .x25 = BitVec.ofNat 64 j) (regs : RegFrame s t) (mem : MemFrame s t) :
    Fixed (retry.res.toState t) m r base (j+1) := by
  have hi : (retry.res.toState t).getReg .x25 = BitVec.ofNat 64 (j+1) := by
    change t.getReg .x25 + BitVec.ofNat 64 1 = _
    rw [ix, ofNat64_add]
  exact ⟨(regs _ (by decide)).trans st.baseR,hi,(regs _ (by decide)).trans st.buf,
    (regs _ (by decide)).trans st.stop,(regs _ (by decide)).trans st.cmp0,
    (regs _ (by decide)).trans st.cmp2,(regs _ (by decide)).trans st.cmp3,
    (mem _ (by decide)).trans st.z,(mem _ (by decide)).trans st.rlo,
    (mem _ (by decide)).trans st.rhi,(mem _ (by decide)).trans st.m0,
    (mem _ (by decide)).trans st.m1,(mem _ (by decide)).trans st.m2,
    (mem _ (by decide)).trans st.m3⟩

theorem run (tape : Tape) (i : Nat) (s : MachineState) (m : Message) (r : Node)
    (base fuel j : Nat) (st : Fixed s m r base j) (pc : s.pc=0x217c)
    (range : fuel+j=7) (hb : base+7<2^25) :
    ∃ steps cyc q off t, Trace VerifyImage.image tape i s steps cyc q q t ∧
      steps ≤ fuel*33+1 ∧ cyc ≤ fuel*175+1 ∧ q ≤ fuel ∧ j ≤ off ∧ off ≤ 7 ∧
      t.pc=0x21f8 ∧ t.getReg .x25=BitVec.ofNat 64 off ∧
      RegFrame s t ∧ MemFrame s t ∧ (off,q) = scanOn tape i m r base fuel j := by
  induction fuel generalizing i s j with
  | zero =>
    have eq : j=7 := by omega
    have endPc := (testPC s st (by omega)).trans (if_pos eq)
    refine ⟨1,1,0,j,test s,.ofSteps (tryOffset_steps _ pc), by decide, by decide,
      le_rfl,le_rfl,by omega,endPc,st.idxR,?_,?_,rfl⟩
    · intro g hg; cases g <;> rfl
    · intro a ha; rfl
  | succ n ih =>
    let d := tape i (reqHMsg (base+j) r m)
    let t := checked s d
    obtain ⟨tr,hpc,hi,rg,mem⟩ := trial tape i s m r base j st pc (by omega) (by omega)
    by_cases accept : hmsgAccept d = true
    · have stop : t.pc = 0x21f8 := hpc.trans (if_pos accept)
      refine ⟨29,158,1,j,t,tr,by omega,by omega,by omega,le_rfl,by omega,stop,hi,rg,mem,?_⟩
      simp only [scanOn,show hmsgAccept (tape i (reqHMsg (base+j) r m)) = true from accept,if_true]
    · have again : t.pc = 0x21f0 := hpc.trans (if_neg accept)
      have rt := retry_steps t again
      obtain ⟨k,c,q,f,last,tail,hk,hc,hq,lf,hf,pf,fi,endR,endM,semantic⟩ :=
        ih (i+1) (retry.res.toState t) (j+1) (fixed_next st hi rg mem) rfl (by omega)
      have path := tr.trans (Trace.ordinary rt tail)
      refine ⟨_,_,1+q,f,last,path.costs rfl rfl (by omega) rfl,?_,?_,by omega,by omega,
        hf,pf,fi,?_,?_,?_⟩
      · change k + 2 + 29 ≤ _; omega
      · change 158 + (2+c) ≤ _; omega
      · intro g hg; exact ((endR g hg).trans (retry_regs t g hg)).trans (rg g hg)
      · intro a ha; exact (endM a ha).trans (mem a ha)
      · have eq : hmsgAccept (tape i (reqHMsg (base+j) r m)) ≠ true := accept
        simp only [scanOn, if_neg eq, ←semantic]


end ShrincsGolfCandidate.V3.Compact2943.VerifyScan
