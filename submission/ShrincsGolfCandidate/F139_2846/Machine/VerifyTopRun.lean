import ShrincsGolfCandidate.F139_2846.Machine.VerifyTopFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTopRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTopWords
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTopTrial

private def flip (pos : Nat) : Bool := decide (pos / 2 ^ 36 % 2 ≠ 0)

private def candidate (q : Fin qTopCap) (b payload : Nat) : Nat :=
  (q.val * K_bf + b) * BGS_T_MSG + payload

private theorem next (q : Fin qTopCap) (b payload : Nat) :
    candidate q b payload + BGS_T_MSG = candidate q (b + 1) payload := by
  unfold candidate
  ring

private theorem query_eq (pos payload : Nat) (q : Fin qTopCap) (cur : NodeM) (b : Fin K_bf) :
    VerifyTopIdeal.request pos payload q cur b = request cur (candidate q b.val payload) (flip pos) := by
  unfold VerifyTopIdeal.request request flip ordered sibling candidate topCandidateNat
  dsimp only
  by_cases h : pos / 2 ^ 36 % 2 = 0
  · simp only [h, if_true, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
  · simp only [h, if_false, ne_eq, not_false_eq_true, decide_true, if_true]

private def accumulate (pk : PublicKey) (pos payload : Nat) (q : Fin qTopCap) (cur : NodeM) :
    Bool → List (Fin K_bf) → OracleComp HashSpec Bool
  | accepted, [] => pure accepted
  | accepted, b :: bs => do
    let a ← qQuery (VerifyTopIdeal.request pos payload q cur b)
    accumulate pk pos payload q cur (accepted || hit (candidate q b.val payload) a pk) bs

private theorem accumulate_eq (pk : PublicKey) (pos payload : Nat) (q : Fin qTopCap) (cur : NodeM)
    (bs : List (Fin K_bf)) (accepted : Bool) :
    accumulate pk pos payload q cur accepted bs =
      (VerifyTopIdeal.loop pk pos payload q cur bs >>= fun result => pure (accepted || result)) := by
  induction bs generalizing accepted with
  | nil => simp [accumulate, VerifyTopIdeal.loop]
  | cons b bs ih =>
    simp only [accumulate, VerifyTopIdeal.loop, bind_assoc, pure_bind]
    congr 1
    funext a
    rw [ih]
    simp only [hit, candidate, topCandidateNat]
    congr 1
    funext res
    exact congrArg pure (by ac_rfl)

private def Indexed (start : Nat) (bs : List (Fin K_bf)) : Prop :=
  ∀ i : Fin bs.length, (bs[i.val]).val = start + i.val

private theorem loop (pk : PublicKey) (pos payload : Nat) (hp : payload < BGS_T_MSG)
    (q : Fin qTopCap) (cur : NodeM) (bs : List (Fin K_bf)) (b : Nat)
    (hlen : bs.length ≤ 12) (hind : Indexed b bs) (s : MachineState) (accepted : Bool)
    (hpc : s.pc = if bs.isEmpty then 0x2810#64 else 0x27a0#64)
    (hs : TrialAt s cur (candidate q b payload) bs.length (flip pos) accepted)
    (hkey : KeyAt s pk) :
    SimRun verifyImage s (accumulate pk pos payload q cur accepted bs) (48 * bs.length)
      (fun t yes c => t.pc = 0x2810#64 ∧ t.getReg .x18 = flag yes ∧
        t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside queryRanges s t ∧ c.cycles ≤ 177 * bs.length) := by
  induction bs generalizing s accepted b with
  | nil =>
    refine (SimRun.of_steps_val accepted (Steps.refl s)).conseq (Nat.zero_le _) ?_
    rintro t yes c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, hs.acceptedReg, rfl, MemEqOutside.refl _ _, Nat.zero_le _⟩
  | cons k ks ih =>
    have hk : k.val = b := by
      simpa only [List.getElem_cons_zero, Nat.add_zero] using hind ⟨0, by simp⟩
    have hn : candidate q b payload < 2 ^ 128 := by
      rw [← hk]
      exact candidate_lt q k payload hp
    have hind' : Indexed (b + 1) ks := by
      intro i
      have hh := hind ⟨i.val + 1, by simp only [List.length_cons]; omega⟩
      simpa only [List.getElem_cons_succ, ← Nat.add_assoc, Nat.add_right_comm b] using hh
    have hlen' : ks.length ≤ 12 := by simp only [List.length_cons] at hlen; omega
    have htrial := run s cur (candidate q b payload) (k :: ks).length (flip pos) accepted pk
      hpc hn (by simp) hlen hs hkey
    simp only [accumulate, query_eq, hk]
    have hfull := htrial.bind
      (ideal₂ := fun a => accumulate pk pos payload q cur (accepted || hit (candidate q b payload) a pk) ks)
      (m₂ := 48 * ks.length) (by
        rintro t a c ⟨htPc, ht, htKey, _, _, _⟩ _
        have htPc' : t.pc = if ks.isEmpty then 0x2810#64 else 0x27a0#64 := by
          cases ks <;> simpa using htPc
        rw [next, List.length_cons, Nat.add_sub_cancel] at ht
        exact ih (b + 1) hlen' hind' t _ htPc' ht htKey)
    refine hfull.conseq (by simp only [List.length_cons]; omega) ?_
    rintro u yes c ⟨t, a, c₁, c₂, ⟨_, _, _, htReg, htMem, htCyc⟩, _,
      ⟨huPc, huYes, huSp, huMem, huCyc⟩, _, rfl⟩ _
    exact ⟨huPc, huYes, huSp.trans (htReg .x2 (by decide)), htMem.trans huMem, by
      simp only [ExecCost.add, List.length_cons]
      omega⟩

/-- Execute all twelve top merges and return their accumulated verdict. -/
theorem runTop (s : MachineState) (pk : PublicKey) (cur : NodeM) (pos payload : Nat)
    (q : Fin qTopCap) (returnPC : Word)
    (hpc : s.pc = 0x2710#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (hpos : pos < 2 ^ 37) (hp : payload < BGS_T_MSG) (hkey : KeyAt s pk)
    (hr : s.getReg .x1 = returnPC) (hal : returnPC &&& ~~~1#64 = returnPC)
    (h0 : s.getReg .x10 = lo pos) (h1 : s.getReg .x11 = lo q.val)
    (h2 : s.getReg .x12 = hi q.val) (h3 : s.getReg .x13 = lo payload)
    (h4 : s.getReg .x14 = (packNodeM cur).1) (h5 : s.getReg .x15 = (packNodeM cur).2) :
    SimRun verifyImage s (VerifyTopIdeal.verify pk pos payload q cur) 627 (fun t b c =>
      t.pc = returnPC ∧ t.getReg .x2 = VerifyStart.stack ∧ t.getReg .x10 = flag b ∧
      MemEqOutside ([(VerifyTopFrame.stack.toNat, VerifyStart.stack.toNat)] ++ queryRanges) s t ∧
      c.cycles ≤ 2184) := by
  obtain ⟨u, hsu, huPc, huSp, huRet, huTrial, huFrame⟩ :=
    VerifyTopFrame.enter s cur pos q.val payload hpc hsp hpos hp h0 h1 h2 h3 h4 h5
  have huKey : KeyAt u pk := ⟨(huFrame _ (by decide)).trans hkey.1, (huFrame _ (by decide)).trans hkey.2⟩
  let bs := List.finRange K_bf
  have hidx : Indexed 0 bs := by intro i; simp [bs]
  have huInit : TrialAt u cur (candidate q 0 payload) bs.length (flip pos) false := by
    simpa only [flip, candidate, M_TOP, bs, List.length_finRange, Nat.add_zero, Nat.mul_assoc] using huTrial
  have hloop := loop pk pos payload hp q cur bs 0 (by decide) hidx u false huPc huInit huKey
  have hideal : accumulate pk pos payload q cur false bs = VerifyTopIdeal.verify pk pos payload q cur := by
    rw [accumulate_eq]
    simp only [Bool.false_or, bind_pure, VerifyTopIdeal.verify, bs]
  rw [hideal] at hloop
  refine (SimRun.steps_then hsu hloop).then_steps_var (M := 15) ?_
  rintro v b c ⟨c', ⟨hvPc, hvAcc, hvSp, hvFrame, hvCyc⟩, _, rfl⟩ _
  have hvRet := (hvFrame (VerifyTopFrame.stack + 88#64) (by decide)).trans (huRet.trans hr)
  obtain ⟨t, hvt, htPc, htSp, htRes, htMem⟩ :=
    VerifyTopFrame.finish v b returnPC hvPc (hvSp.trans huSp) hvAcc hvRet hal
  refine ⟨15, 15, t, le_rfl, hvt, htPc, htSp, htRes, ?_, ?_⟩
  · intro p hOut
    simp only [MachineState.getMem, htMem]
    exact huFrame.append hvFrame p hOut
  · have hc : c'.cycles ≤ 2124 := hvCyc
    simp only [ExecCost.add]
    omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTopRun
