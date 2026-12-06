import ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowFinish

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowStage

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowControl (Fixed offsetAddr)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowAuth (authOffset)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtRowStep (NodeAt stepClobbers)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowFinish (AuthAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteTreeFrame (Valid)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsSeedLoop (address_toNat)

open private parents parent left_lt right_lt from ShrincsGolfCandidate.F139_2846.Machine.SignHtRows
open private request from ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowRun

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

abbrev workFrame : List (Nat × Nat) := [(0x1000, 0x1040), (0x1180, 0x11a0), (0x4000, 0x8000)]
abbrev frame (l : Fin 4) (k : Nat) := workFrame ++ SignHtCompleteRowFinish.frame l k
abbrev clobbers := SignHtCompleteRowControl.startClobbers ++ stepClobbers ++ SignHtCompleteRowFinish.clobbers

private theorem fixed_same {s t : MachineState} {p tree : Word} {l : Fin 4} {lf : Nat}
    (h : Fixed s p tree l lf) (hr : RegsPreserved stepClobbers s t)
    (hm : ∀ d ≤ 48, t.getMem (p + BitVec.ofNat 64 d) = s.getMem (p + BitVec.ofNat 64 d)) :
    Fixed t p tree l lf :=
  ⟨(hr .x2 (by decide)).trans h.stack, (hr .x8 (by decide)).trans h.treeReg,
    (hr .x19 (by decide)).trans h.answerReg, (hr .x22 (by decide)).trans h.radixReg,
    (hr .x23 (by decide)).trans h.strideReg, (hr .x26 (by decide)).trans h.heightReg,
    (hm 8 (by decide)).trans h.wirePtr, (hm 16 (by decide)).trans h.offsetPtr,
    (hm 24 (by decide)).trans h.childPtr, (hm 32 (by decide)).trans h.parentPtr,
    (hm 40 (by decide)).trans h.header, (hm 48 (by decide)).trans h.selectedMem⟩

private theorem work_frame {s t : MachineState} {n : Nat}
    (h : MemEqOutside (SignHtCompleteRowRun.frame 0 n) s t) (hn : n ≤ 512) :
    MemEqOutside workFrame s t := by
  apply h.mono
  intro a ha r hr
  simp only [SignHtCompleteRowRun.frame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ha _ (by simp [workFrame])
  · exact ha _ (by simp [workFrame])
  · have hh := ha (0x4000, 0x8000) (by simp [workFrame])
    simp only [Prod.fst, Prod.snd] at hh ⊢
    omega

private theorem mem_high {s t : MachineState} (h : MemEqOutside workFrame s t) (a : Word)
    (ha : 0x8000 ≤ a.toNat) : t.getMem a = s.getMem a := by
  apply h
  intro r hr
  simp only [workFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> right <;> simp only [Prod.snd] <;> omega

private theorem idx_lt (l : Fin 4) (lf k n : Nat)
    (hf : lf < 2 ^ htH l) (hn : k + n = htH l) (hk : k < htH l) :
    (lf / 2 ^ k) ^^^ 1 < 2 ^ n := by
  apply Nat.xor_lt_two_pow
  · apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ k)).2
    rw [← pow_add, Nat.add_comm n k, hn]
    exact hf
  · exact Nat.one_lt_two_pow (by omega)

private theorem row_eq_on {α : Type} (f g : Nat → OracleComp HashSpec α) (m i : Nat)
    (h : ∀ j, i ≤ j → j < i + m → f j = g j) :
    SignBgsSchedule.row f m i = SignBgsSchedule.row g m i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [SignBgsSchedule.row, SignBgsSchedule.row, h i le_rfl (by omega)]
    rw [ih (i + 1) (fun j hj hlt => h j (by omega) (by omega))]

private theorem parents_eq (l : Fin 4) (tree : Word) (k n : Nat) (xs : Fin (2 ^ (n + 1)) → NodeM) :
    parents l tree k n xs =
      SignBgsSchedule.row (request l k tree (fun j => xs ⟨j % 2 ^ (n + 1), Nat.mod_lt _ (by positivity)⟩)) (2 ^ n) 0 := by
  unfold parents
  apply row_eq_on
  intro i _ hi
  have hi' : i < 2 ^ n := by omega
  have hLeft : 2 * i < 2 ^ (n + 1) := left_lt n ⟨i, hi'⟩
  have hRight : 2 * i + 1 < 2 ^ (n + 1) := right_lt n ⟨i, hi'⟩
  simp only [parent, request, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hLeft, Nat.mod_eq_of_lt hRight,
    Fin.val_mk]

structure Post (s t : MachineState) (p tree : Word) (l : Fin 4) (lf k n : Nat)
    (ys : Fin (2 ^ n) → BitVec 256) (c : ExecCost) : Prop where
  pc : t.pc = (if k < htH l then 0x2470#64 else 0x2568#64)
  fixed : Fixed t p tree l lf
  height : t.getReg .x21 = BitVec.ofNat 64 (k + 1)
  size : t.getReg .x24 = BitVec.ofNat 64 (2 ^ n)
  nodes : ∀ j, NodeAt t j.val (loNodeM (ys j))
  auth : k < htH l →
    AuthAt t l k (loNodeM (ys ⟨((lf / 2 ^ k) ^^^ 1) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩))
  answer : ∀ j : Fin (2 ^ n), j.val + 1 = 2 ^ n → AnswerAt t (ys j)
  regs : RegsPreserved clobbers s t
  mem : MemEqOutside (frame l k) s t
  time : c.cycles ≤ 183 * 2 ^ n + 32
  blocks : c.blocks = 2 ^ n
  calls : c.calls = 2 ^ n

/-- Merge one height and publish its authentication node when it is below the root. -/
theorem run (s : MachineState) (p tree : Word) (l : Fin 4) (lf k n : Nat)
    (xs : Fin (2 ^ (n + 1)) → NodeM) (hl : l ≠ 3) (hp : Valid p) (hStack : 0x8000 ≤ p.toNat)
    (hLf : lf < 2 ^ htH l) (hK : 0 < k) (hKN : k + n = htH l) (hN : n ≤ 9)
    (hpc : s.pc = 0x2470#64) (h : Fixed s p tree l lf)
    (hHeight : s.getReg .x21 = BitVec.ofNat 64 k)
    (hSize : s.getReg .x24 = BitVec.ofNat 64 (2 ^ (n + 1)))
    (hOff : s.getByte (offsetAddr l) = BitVec.ofNat 8 (authOffset l))
    (hNodes : ∀ j, NodeAt s j.val (xs j)) :
    SimRun signImage s (parents l tree k n xs) (45 * 2 ^ n + 32)
      (fun t ys c => Post s t p tree l lf k n ys c) := by
  have hHt : htH l ≤ 10 := by fin_cases l <;> decide
  have hLf' : lf < 1024 := hLf.trans_le (Nat.pow_le_pow_right (by decide) hHt)
  have hCap : 2 ^ n ≤ 512 := Nat.pow_le_pow_right (by decide) hN
  obtain ⟨u, hsu, huPc, huAt, huSize, huReg, huMem⟩ :=
    SignHtCompleteRowControl.start s p tree l lf k n hp hpc h (by omega) hN hHeight hSize
  let ns (j : Nat) := xs ⟨j % 2 ^ (n + 1), Nat.mod_lt _ (by positivity)⟩
  have hRun := SignHtCompleteRowRun.row_run u l k 0 (2 ^ n) tree ns (by omega) (by omega)
    (by simpa only [if_neg (show 2 ^ n ≠ 0 from (by positivity : 0 < 2 ^ n).ne')] using huPc)
    (by simpa only [Nat.zero_add] using huAt) (by
      intro i _ hi
      have he : i < 2 ^ (n + 1) := by rw [pow_succ]; omega
      have hs := hNodes ⟨i, he⟩
      simpa only [ns, Nat.mod_eq_of_lt he, NodeAt, MachineState.getMem, huMem] using hs)
  let post (t : MachineState) (ys : Fin (2 ^ n) → BitVec 256) (c : ExecCost) :=
    Post s t p tree l lf k n ys ((ExecCost.mk 10 10 0 0).add c)
  have hTail := hRun.then_steps_var (M := 22) (Q := post) (by
    intro v ys c hv _
    have hvMem := work_frame hv.mem hCap
    have huvFixed : Fixed u p tree l lf :=
      ⟨(huReg .x2 (by decide)).trans h.stack, (huReg .x8 (by decide)).trans h.treeReg,
        (huReg .x19 (by decide)).trans h.answerReg, (huReg .x22 (by decide)).trans h.radixReg,
        (huReg .x23 (by decide)).trans h.strideReg, (huReg .x26 (by decide)).trans h.heightReg,
        by simpa only [MachineState.getMem, huMem] using h.wirePtr,
        by simpa only [MachineState.getMem, huMem] using h.offsetPtr,
        by simpa only [MachineState.getMem, huMem] using h.childPtr,
        by simpa only [MachineState.getMem, huMem] using h.parentPtr,
        by simpa only [MachineState.getMem, huMem] using h.header,
        by simpa only [MachineState.getMem, huMem] using h.selectedMem⟩
    have hvFixed := fixed_same huvFixed hv.regs (fun d hd => by
      apply mem_high hvMem
      have hb := hp.2
      rw [address_toNat p d (by omega)]
      omega)
    have hvHeight := (hv.regs .x21 (by decide)).trans ((huReg .x21 (by decide)).trans hHeight)
    have hvOffset : v.getByte (offsetAddr l) = BitVec.ofNat 8 (authOffset l) := by
      unfold MachineState.getByte
      rw [mem_high hvMem _ (by fin_cases l <;> decide)]
      simpa only [MachineState.getByte, MachineState.getMem, huMem] using hOff
    let j : Fin (2 ^ n) := ⟨((lf / 2 ^ k) ^^^ 1) % 2 ^ n, Nat.mod_lt _ (by positivity)⟩
    obtain ⟨m, t, hm, hvt, htPc, htFixed, htHeight, htAuth, htReg, htMem⟩ :=
      SignHtCompleteRowFinish.finish v p tree l lf k (loNodeM (ys j)) hl hp hStack hLf' ⟨hK, by omega⟩
        hv.pc hvFixed hvHeight hvOffset (fun hk => by
          simpa only [j, Nat.mod_eq_of_lt (idx_lt l lf k n hLf hKN hk), Nat.zero_add] using hv.nodes j)
    have hMem := (show MemEqOutside workFrame s u from fun a _ => by
      simp only [MachineState.getMem, huMem]).trans hvMem
    have hAuthLo (a : Word) (ha : a.toNat < 0x2cd8 ∨ 0x4000 ≤ a.toNat) : t.getMem a = v.getMem a := by
      apply htMem
      intro r hr
      by_cases hk : k < htH l
      · simp only [SignHtCompleteRowFinish.frame, if_pos hk] at hr
        rcases List.mem_singleton.mp hr with rfl
        simp only [SignHtCompleteRowAuth.range, Prod.fst, Prod.snd]
        have hIndex : authOffset l + k - 1 < 36 := by
          fin_cases l <;> first | contradiction |
            (simp (config := {decide := true}) [authOffset, htH] at hk ⊢; omega)
        omega
      · simp [SignHtCompleteRowFinish.frame, hk] at hr
    refine ⟨m, m, t, hm, hvt, htPc, htFixed, htHeight,
      (htReg .x24 (by decide)).trans ((hv.regs .x24 (by decide)).trans huSize), ?_, htAuth, ?_,
      ((huReg.mono (fun _ x => reg_mem_of_subset (by decide) x)).trans
        (hv.regs.mono (fun _ x => reg_mem_of_subset (by decide) x)) (fun _ x => x) (fun _ x => x)).trans
        htReg (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x),
      hMem.append htMem, ?_, ?_, ?_⟩
    · intro j'
      have hs : NodeAt v j'.val (loNodeM (ys j')) := by
        simpa only [Nat.zero_add] using hv.nodes j'
      have hKeep (d : Nat) (hd : d ≤ 8) :
          t.getMem (SignHtRowStep.treeAddress j'.val + BitVec.ofNat 64 d) =
            v.getMem (SignHtRowStep.treeAddress j'.val + BitVec.ofNat 64 d) := by
        apply hAuthLo
        right
        have hj := j'.isLt
        rw [SignHtRowStep.treeAddress, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
        omega
      have h0 := hKeep 0 (by decide)
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
      exact ⟨h0.trans hs.1, (hKeep 8 (by decide)).trans hs.2⟩
    · intro j' hj
      have he := hv.lastAnswer j' hj
      unfold AnswerAt at he ⊢
      simpa only [hAuthLo 0x1180#64 (by decide), hAuthLo 0x1188#64 (by decide),
        hAuthLo 0x1190#64 (by decide), hAuthLo 0x1198#64 (by decide)] using he
    · change 10 + (c.cycles + m) ≤ _
      have ht := hv.time
      omega
    · simpa only [ExecCost.add, Nat.zero_add, Nat.add_zero] using hv.blocks
    · simpa only [ExecCost.add, Nat.zero_add, Nat.add_zero] using hv.calls)
  rw [parents_eq l tree k n xs]
  refine (SimRun.steps_then hsu hTail).conseq (by omega) ?_
  rintro t ys c ⟨_, ht, _, rfl⟩ _
  exact ht

end ShrincsGolfCandidate.F139_2846.Machine.SignHtCompleteRowStage
