import ShrincsGolfCandidate.F139_2846.Machine.SignDigestTrial
import ShrincsGolfCandidate.F139_2846.Machine.SignWotsSearch

namespace ShrincsGolfCandidate.F139_2846.Machine.SignDigestLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
open ShrincsGolfCandidate.F139_2846.Machine.SignDigestRank (RankLimit)
open ShrincsGolfCandidate.F139_2846.Machine.SignDigestGate (PayloadLimit)
open ShrincsGolfCandidate.F139_2846.Machine.SignDigestQuery (Args clobbers)
open ShrincsGolfCandidate.F139_2846.Machine.SignDigestTrial

set_option maxRecDepth 8000

abbrev loopClobbers : List Reg := .x21 :: clobbers

structure LoopState (s : MachineState) (l : Fin 4) (lf ctr limit : Nat)
    (tree : Word) (child : BitVec 256) (rp pp : Word) (target : Nat) : Prop where
  args : Args s l lf ctr tree child
  rank : RankLimit s rp l
  payload : PayloadLimit s pp l target
  limitWord : s.getReg .x6 = BitVec.ofNat 64 limit

theorem LoopState.of_frame {s t : MachineState} {l : Fin 4} {lf ctr limit : Nat}
    {tree : Word} {child : BitVec 256} {rp pp : Word} {target : Nat}
    (h : LoopState s l lf ctr limit tree child rp pp target) (ht : TablesOutside rp pp)
    (hr : RegsPreserved clobbers s t) (hm : MemEqOutside ranges s t) :
    LoopState t l lf ctr limit tree child rp pp target := by
  obtain ⟨hl, hp⟩ := tables_of_frame ht h.rank h.payload hr hm
  exact ⟨args_of_frame h.args hr, hl, hp, (hr _ (by decide)).trans h.limitWord⟩

shrincs_block bump := symRun {} sign_block_144c 0x144c#64 3
shrincs_block jumpBack := symRun {} sign_block_1454 0x1454#64 2

private theorem next (s : MachineState) (l : Fin 4) (lf ctr limit : Nat)
    (tree : Word) (child : BitVec 256) (rp pp : Word) (target : Nat)
    (hpc : s.pc = 0x144c#64) (hlt : ctr < limit) (hlim : limit < 2 ^ 64)
    (h : LoopState s l lf ctr limit tree child rp pp target) :
    ∃ k t, k ≤ 3 ∧ Steps signImage s k k t ∧
      t.pc = (if ctr + 1 = limit then 0x1564#64 else 0x13e0#64) ∧
      LoopState t l lf (ctr + 1) limit tree child rp pp target ∧
      RegsPreserved loopClobbers s t ∧ t.mem = s.mem := by
  let u := bump.res.toState s
  have ho : bump.res.obligs s := by simp [Result.obligs, bump.res, Oblig.all]
  have hs := symRun_sound bump codeAt_sign_block_144c s hpc ho
  have hadd : s.getReg .x21 + 1#64 = BitVec.ofNat 64 (ctr + 1) := by
    rw [h.args.counter, bv_ofNat_add]
  have heq : BitVec.ofNat 64 (ctr + 1) = BitVec.ofNat 64 limit ↔ ctr + 1 = limit := by
    constructor
    · intro he
      have hh := congrArg BitVec.toNat he
      rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hlim] at hh
    · intro he; rw [he]
  have huPc : u.pc = if ctr + 1 = limit then 0x1564#64 else 0x1454#64 := by
    simp only [u, bump.res, Result.toState, SymState.toState, E.eval, CmpOp.eval, BinOp.eval,
      beq_iff_eq, hadd, h.limitWord, heq]
  have huReg : RegsPreserved loopClobbers s u :=
    SymState.regsPreserved (st := bump.res.st) rfl s _
  have huSt : LoopState u l lf (ctr + 1) limit tree child rp pp target :=
    ⟨⟨h.args.queryPointer, h.args.answerPointer, hadd, h.args.base, h.args.tree,
        h.args.child₀, h.args.child₁, h.args.child₂, h.args.child₃⟩,
      ⟨h.rank.address, h.rank.valid0, h.rank.valid1, h.rank.value⟩,
      ⟨h.payload.address, h.payload.valid, h.payload.limit, h.payload.divisor, h.payload.targetWord⟩,
      h.limitWord⟩
  by_cases hn : ctr + 1 = limit
  · rw [if_pos hn] at huPc ⊢
    exact ⟨2, u, by decide, hs, huPc, huSt, huReg, rfl⟩
  · rw [if_neg hn] at huPc ⊢
    have hoj : jumpBack.res.obligs u := by simp [Result.obligs, jumpBack.res, Oblig.all]
    let t := jumpBack.res.toState u
    have hj := symRun_sound jumpBack codeAt_sign_block_1454 u huPc hoj
    have htReg : RegsPreserved loopClobbers u t :=
      SymState.regsPreserved (st := jumpBack.res.st) rfl u _
    have ht : LoopState t l lf (ctr + 1) limit tree child rp pp target :=
      ⟨⟨huSt.args.queryPointer, huSt.args.answerPointer, huSt.args.counter, huSt.args.base, huSt.args.tree,
          huSt.args.child₀, huSt.args.child₁, huSt.args.child₂, huSt.args.child₃⟩,
        ⟨huSt.rank.address, huSt.rank.valid0, huSt.rank.valid1, huSt.rank.value⟩,
        ⟨huSt.payload.address, huSt.payload.valid, huSt.payload.limit, huSt.payload.divisor, huSt.payload.targetWord⟩,
        huSt.limitWord⟩
    exact ⟨3, t, le_rfl, hs.trans hj, rfl, ht, huReg.trans htReg (fun _ x => x) (fun _ x => x), rfl⟩

structure Done (s t : MachineState) (i n : Nat) (r : Option (Nat × BitVec 256)) (c : ExecCost) : Prop where
  resultState : match r with
    | none => t.pc = 0x1564#64
    | some (j, a) => i ≤ j ∧ j < i + n ∧ t.pc = 0x1458#64 ∧
        AnswerAt t a ∧ t.getReg .x21 = BitVec.ofNat 64 j
  regs : RegsPreserved loopClobbers s t
  mem : MemEqOutside ranges s t
  cycles : c.cycles ≤ 162 * n
  blocks : c.blocks = (r.map (fun x => x.1 + 1 - i)).getD n
  calls : c.calls = c.blocks

/-- Run digest trials through the first success or the common rejection exit. -/
theorem search (l : Fin 4) (lf limit : Nat) (tree : Word) (child : BitVec 256)
    (rp pp : Word) (target n i : Nat) (s : MachineState)
    (hl : lf < 4096) (hlim : limit ≤ 2 ^ 24) (ht : target < htT l) (htables : TablesOutside rp pp)
    (hcount : i + n = limit) (hpc : s.pc = (if n = 0 then 0x1564#64 else 0x13e0#64))
    (hst : LoopState s l lf i limit tree child rp pp target) :
    SimRun signImage s (SignWotsSearch.search l lf tree child target n i) (30 * n) (Done s · i n · ·) := by
  induction n generalizing s i with
  | zero =>
    refine (SimRun.of_steps_val none (Steps.refl s)).conseq le_rfl ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by decide, rfl, rfl⟩
  | succ n ih =>
    have hround := round s l lf i tree child rp pp target hpc hl (by omega) ht
      hst.args htables hst.rank hst.payload
    let tail := fun a : BitVec 256 =>
      if wotsAcceptAns l a target then pure (some (i, a)) else SignWotsSearch.search l lf tree child target n (i + 1)
    have hrun := hround.bind (ideal₂ := tail) (m₂ := 3 + 30 * n) (by
      intro t a c hc _
      by_cases good : wotsAcceptAns l a target = true
      · rw [show tail a = pure (some (i, a)) by simp [tail, good]]
        refine (SimRun.of_steps_val (some (i, a)) (Steps.refl t)).conseq (by omega)
          (P₂ := fun u r cu => Done t u i (n + 1) r (c.add cu)) ?_
        rintro u r cu ⟨rfl, rfl, rfl⟩ _
        exact ⟨⟨le_rfl, by omega, by simpa only [if_pos good] using hc.pc, hc.answer,
            (hc.regs .x21 (by decide)).trans hst.args.counter⟩,
          RegsPreserved.refl _ _, MemEqOutside.refl _ _,
          by simp only [ExecCost.add]; have := hc.cycles; omega,
          by simp [ExecCost.add, hc.blocks], by simp [ExecCost.add, hc.blocks, hc.calls]⟩
      · rw [show tail a = SignWotsSearch.search l lf tree child target n (i + 1) by simp [tail, good]]
        have hreject : t.pc = 0x144c#64 := by simpa only [if_neg good] using hc.pc
        obtain ⟨k, u, hk, htu, huPc, huState, huReg, huMem⟩ :=
          next t l lf i limit tree child rp pp target hreject (by omega) (by omega)
            (hst.of_frame htables hc.regs hc.mem)
        have hzero : (i + 1 = limit) ↔ n = 0 := by omega
        have hTail := ih (i + 1) u (by omega) (by simpa only [hzero] using huPc) huState
        refine (SimRun.steps_then htu hTail).conseq (by omega)
          (P₂ := fun out r cu => Done t out i (n + 1) r (c.add cu)) ?_
        rintro out r cu ⟨c', hout, _, rfl⟩ _
        refine ⟨?_, huReg.trans hout.regs (fun _ x => x) (fun _ x => x),
          fun p hv => (hout.mem p hv).trans (by simp only [MachineState.getMem, huMem]),
          ?_, ?_, ?_⟩
        · cases r with
          | none => exact hout.resultState
          | some val =>
            obtain ⟨j, a⟩ := val
            obtain ⟨hj, hj', hpc, ha, hctr⟩ := hout.resultState
            exact ⟨by omega, by omega, hpc, ha, hctr⟩
        · simp only [ExecCost.add, Nat.zero_add]; have := hc.cycles; have := hout.cycles; omega
        · simp only [ExecCost.add, Nat.zero_add, hc.blocks, hout.blocks]
          cases r with
          | none => simp [Nat.add_comm]
          | some val =>
            have hj := (show i + 1 ≤ val.1 from (by
              cases val
              exact hout.resultState.1))
            simp only [Option.map_some, Option.getD_some]
            omega
        · simp only [ExecCost.add, Nat.zero_add, hc.blocks, hc.calls, hout.calls])
    refine hrun.conseq (by omega) ?_
    rintro t r c ⟨u, a, c₁, c₂, hc₁, _, hc₂, _, rfl⟩ _
    exact ⟨hc₂.resultState, (hc₁.regs.mono (by intro r h; exact List.mem_cons_of_mem _ h)).trans
      hc₂.regs (fun _ h => h) (fun _ h => h), hc₁.mem.trans hc₂.mem, hc₂.cycles, hc₂.blocks, hc₂.calls⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignDigestLoop
