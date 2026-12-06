import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsEdge

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsLevel

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsChain
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsFrame
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsCalls
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsHead
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsLeaf
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields (At)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsEdge
open private first_prep second_prep merge_prep next_level
  from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsEdge

def levelProgram (d : HMsgDecoded) (sig : Sig) (r : Fin 12) (k idx : Nat) (cur : NodeC) :
    OracleComp HashSpec NodeC := do
  let c ← VerifyBgsRound.chain (fun j x => reqBgsEdge r.val (owner d r) k idx j (tree d) x)
    0 cur (cap r k)
  let b ← VerifyBgsRound.chain (fun j x => reqBgsEdge r.val (owner d r) k (idx ^^^ 1) j (tree d) x)
    (cap r k - digit d r k) (edgeNode sig r k) (digit d r k)
  let p := ordered idx c b
  let a ← qQuery (reqBgsMerge r.val (owner d r) k (idx / 2) (tree d) p.1 p.2)
  return loNodeC a

def levelCount (d : HMsgDecoded) (r : Fin 12) (k : Nat) : Nat := cap r k + digit d r k + 1

private theorem slot_chain_frame {s t : MachineState} {sig : Sig}
    (h : WireSlots.At s (Wire.sigParts sig)) (hm : MemEqOutside bodyRanges s t) :
    WireSlots.At t (Wire.sigParts sig) := h.of_frame hm (by decide)

private theorem bits_live {s t : MachineState} {a : NodeC}
    (h : RegsPreserved VerifyAccBgsChain.clobbers s t)
    (h0 : s.getReg .x23 = (chainSlot a).1) (h1 : s.getReg .x24 = (chainSlot a).2.1)
    (h2 : s.getReg .x27 = (chainSlot a).2.2) :
    t.getReg .x23 = (chainSlot a).1 ∧ t.getReg .x24 = (chainSlot a).2.1 ∧
      t.getReg .x27 = (chainSlot a).2.2 :=
  ⟨(h _ (by decide)).trans h0, (h _ (by decide)).trans h1, (h _ (by decide)).trans h2⟩

private theorem merge_run (s : MachineState) (d : HMsgDecoded) (r : Fin 12) (k : Fin 4)
    (idx : Nat) (a b : NodeC) (hi : idx < 16) (hp : s.pc = 0x20f8#64)
    (h : Stage s d r k idx)
    (h0 : s.getReg .x23 = (chainSlot a).1) (h1 : s.getReg .x24 = (chainSlot a).2.1)
    (h2 : s.getReg .x27 = (chainSlot a).2.2) (hb : SlotAt s right b) (hd : At s d) :
    let p := ordered idx a b
    SimRun verifyImage s (do
      let ans ← qQuery (reqBgsMerge r.val (owner d r) k.val (idx / 2) (tree d) p.1 p.2)
      return loNodeC ans) 82 (fun t cur c => Saved t ∧ LevelRegs t d r k.val (idx / 2) cur ∧
        MemEqOutside bodyRanges s t ∧ c.cycles ≤ 220 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  dsimp only
  obtain ⟨hstep, hargs, hinput, hm⟩ := merge_prep s d r k idx a b hi hp h h0 h1 h2 hb hd
  have hlim : (mergeHeader d r k.val idx).toNat < 2 ^ 60 := by
    have h₀ := Nat.mod_lt r.val (by decide : 0 < 16)
    have h₁ := Nat.mod_lt (owner d r) (by decide : 0 < 256)
    have h₂ := Nat.mod_lt k.val (by decide : 0 < 8)
    have h₃ := Nat.mod_lt (idx / 2) (by decide : 0 < 16)
    simp only [mergeHeader, w0BgsMerge, BitVec.toNat_ofNat]
    omega
  have hquery :
      VerifyMergeChain.request (mergeHeader d r k.val idx) (tree d)
        (if VerifyAccBgsEdge.flip idx then b else a) (if VerifyAccBgsEdge.flip idx then a else b) =
      reqBgsMerge r.val (owner d r) k.val (idx / 2) (tree d) (ordered idx a b).1 (ordered idx a b).2 := by
    by_cases hz : idx % 2 = 0 <;>
      simp [VerifyAccBgsEdge.flip, hz, ordered, VerifyMergeChain.request, reqBgsMerge]
  have hMerge := call_merge hargs (by decide) hlim
  rw [hquery] at hMerge
  have hpost := (SimRun.steps_then hstep hMerge).then_steps_var (M := 28)
      (Q := fun t ans c => Saved t ∧ LevelRegs t d r k.val (idx / 2) (loNodeC ans) ∧
        MemEqOutside bodyRanges s t ∧ c.cycles ≤ 220 ∧ c.blocks = 1 ∧ c.calls = 1) (by
    rintro t ans c ⟨c', ⟨htpc, htAns, htR, htM, htCy, htB, htC⟩, _, rfl⟩ _
    obtain ⟨z, n, cyc, hn, hcy, htStep, hzS, hzL, hzM⟩ :=
      next_level t d r k idx ans htpc (hinput.of_merge htM htR) htAns
    exact ⟨n, cyc, z, hn, htStep, hzS, hzL, (hm.trans (merge_frame htM)).trans hzM,
      by simp only [ExecCost.add]; omega, by simpa [ExecCost.add], by simpa [ExecCost.add]⟩)
  refine (hpost.map loNodeC).conseq le_rfl ?_
  rintro t a c ⟨ans, h, rfl⟩ _
  exact h

theorem level_run (s : MachineState) (d : HMsgDecoded) (sig : Sig) (r : Fin 12) (k : Fin 4)
    (idx : Nat) (cur : NodeC) (hi : idx < 16) (hk : k.val < depth r) (hs : Saved s)
    (hf : LevelRegs s d r (k.val + 1) idx cur) (hd : At s d)
    (hw : WireSlots.At s (Wire.sigParts sig)) (hr : RodataAt verifyImage s) :
    SimRun verifyImage s (levelProgram d sig r k.val idx cur) 1050
      (fun t a c => Saved t ∧ LevelRegs t d r k.val (idx / 2) a ∧ MemEqOutside bodyRanges s t ∧
        c.cycles ≤ 400 + 173 * levelCount d r k.val ∧
        c.blocks = levelCount d r k.val ∧ c.calls = levelCount d r k.val) := by
  let n₁ := cap r k.val
  let n₂ := digit d r k.val
  have h₁ : n₁ ≤ 12 := cap_le r k.castSucc
  have h₂ : n₂ ≤ n₁ := digit_le d r k.val (by rw [width_eq]; omega)
  obtain ⟨hstep, hargs, hstage, h22, hm⟩ := first_prep s d r k idx cur hi hs hf hd hr
  have hc := call_chain hargs (by decide) (by omega) (edge_budget d r k idx (0 + n₁) (by omega))
  rw [edge_ideal d r k idx 0 n₁ (by omega) cur] at hc
  let P := fun (t : MachineState) (a : NodeC) (c : ExecCost) =>
    t.pc = 0x2084#64 ∧ SlotAt t left a ∧ Stage t d r k idx ∧ t.getReg .x22 = lo k.val ∧
      MemEqOutside bodyRanges s t ∧ c.cycles ≤ 54 + 173 * n₁ ∧ c.blocks = n₁ ∧ c.calls = n₁
  have hCurrent := (SimRun.steps_then hstep hc).conseq (m₂ := 471) (P₂ := P) (by omega) (by
    rintro t a c ⟨c', ⟨htpc, htNode, htR, htM, htCy, htB, htC⟩, _, rfl⟩ _
    exact ⟨htpc, htNode, hstage.of_chain htM htR, (htR _ (by decide)).trans h22,
      hm.trans (chain_frame htM), by simp only [ExecCost.add]; omega,
      by simpa [ExecCost.add], by simpa [ExecCost.add]⟩)
  let Q := fun (v : MachineState) (a b : NodeC) (c : ExecCost) =>
    v.pc = 0x20f8#64 ∧ SlotAt v right b ∧ Stage v d r k idx ∧
      v.getReg .x23 = (chainSlot a).1 ∧ v.getReg .x24 = (chainSlot a).2.1 ∧
      v.getReg .x27 = (chainSlot a).2.2 ∧ MemEqOutside bodyRanges s v ∧
      c.cycles ≤ 63 + 173 * n₂ ∧ c.blocks = n₂ ∧ c.calls = n₂
  -- Keep the current endpoint in the oracle computation until the sibling chain returns.
  have hCombined := hCurrent.bind (m₂ := 477 + 82)
      (ideal₂ := fun a => do
        let b ← VerifyBgsRound.chain (fun j x => reqBgsEdge r.val (owner d r) k.val (idx ^^^ 1) j (tree d) x)
          (n₁ - n₂) (edgeNode sig r k.val) n₂
        let p := ordered idx a b
        let ans ← qQuery (reqBgsMerge r.val (owner d r) k.val (idx / 2) (tree d) p.1 p.2)
        return loNodeC ans)
      (P₂ := fun _ _ _ t x c => Saved t ∧ LevelRegs t d r k.val (idx / 2) x ∧
        MemEqOutside bodyRanges s t ∧ c.cycles ≤ 283 + 173 * n₂ ∧
        c.blocks = n₂ + 1 ∧ c.calls = n₂ + 1) (by
    rintro u a c ⟨huPc, huA, huS, h22', huM, _, _, _⟩ _
    obtain ⟨hsteps, hargs, hstage, ha0, ha1, ha2, hmem⟩ :=
      second_prep u d sig r k idx a hi hk huPc huS h22' huA (digest_frame hd (body_frame huM))
        (slot_chain_frame hw huM)
    have hbudget := edge_budget d r k (idx ^^^ 1) (n₁ - n₂ + n₂) (by omega)
    have h := call_chain hargs (by decide) (by omega) hbudget
    rw [edge_ideal d r k (idx ^^^ 1) (n₁ - n₂) n₂ (by omega) (edgeNode sig r k.val)] at h
    have hSecond := (SimRun.steps_then hsteps h).conseq (m₂ := 477) (P₂ := fun t b c => Q t a b c)
      (by omega) (by
      rintro v b c' ⟨c'', ⟨hvPc, hvB, hvR, hvM, hvCy, hvBlocks, hvCalls⟩, _, rfl⟩ _
      obtain ⟨h0, h1, h2⟩ := bits_live hvR ha0 ha1 ha2
      exact ⟨hvPc, hvB, hstage.of_chain hvM hvR, h0, h1, h2,
        (huM.trans hmem).trans (chain_frame hvM), by simp only [ExecCost.add]; omega,
        by simpa [ExecCost.add], by simpa [ExecCost.add]⟩)
    refine hSecond.bind_accumulate (m₂ := 82) ?_
    rintro v b c' ⟨hvPc, hvNode, hvS, h0, h1, h2, hvM, hcy, hblk, hcall⟩ _
    refine (merge_run v d r k idx a b hi hvPc hvS h0 h1 h2 hvNode
      (digest_frame hd (body_frame hvM))).conseq le_rfl ?_
    rintro t x c'' ⟨htSaved, htL, htM, htCy, htB, htC⟩ _
    exact ⟨htSaved, htL, hvM.trans htM, by simp only [ExecCost.add]; omega,
      by simp [ExecCost.add, hblk, htB], by simp [ExecCost.add, hcall, htC]⟩)
  refine hCombined.conseq (by decide) ?_
  rintro t x c ⟨_, _, c₁, c₂, ⟨_, _, _, _, _, hcy, hb, hc⟩, _,
    ⟨htS, htL, htM, htCy, htB, htC⟩, _, rfl⟩ _
  refine ⟨htS, htL, htM, ?_, ?_, ?_⟩ <;>
    simp only [ExecCost.add, levelCount] <;> change _ <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsLevel
