-- Modified 2026-12-15 (second and third follow-up entries): salt-retry limit set to 50,331,648, then to 37,748,736 and loaded by lui+slli.
import ShrincsGolfCandidate.Match.Machine.SignTopAtt
import ShrincsGolfCandidate.Match.Machine.SignTopInv
import ShrincsGolfCandidate.Match.Machine.SgColdLib
import ShrincsGolfCandidate.Match.BudGen

/-! # Lane S0: one attempt and the whole loop, in lockstep with `signLoopS` -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Correct
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Frames -/

theorem _root_.ShrincsGolfCandidate.S2769.Machine.DigestInMem.frame {s t : MachineState} {gd : GoodDigest} (h : DigestInMem s gd)
    (hm : ∀ a : Word, 0x10e0 ≤ a.toNat ∧ a.toNat < 0x1120 ∨ 0x1400 ≤ a.toNat ∧ a.toNat < 0x1578 → t.getMem a = s.getMem a) : DigestInMem t gd := by
  have e : ∀ n k : Nat, n + k < 2 ^ 32 → 0x10e0 ≤ n + k ∧ n + k < 0x1120 ∨ 0x1400 ≤ n + k ∧ n + k < 0x1578 →
      t.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) = s.getMem (BitVec.ofNat 64 n + BitVec.ofNat 64 k) := fun n k h1 h2 => by
    rw [bv_ofNat_add]; exact hm _ (by rwa [bv_ofNat_toNat_of_lt (by omega)])
  exact ⟨(hm _ (by decide)).trans h.pos, fun l hl => (e 0x10e0 _ (by omega) (by omega)).trans (h.leaf l hl), (hm _ (by decide)).trans h.own0, (hm _ (by decide)).trans h.uLog,
    fun r hr => (e 0x1400 _ (by omega) (by omega)).trans (h.leaves r hr),
    fun r hr => (e 0x1480 _ (by omega) (by omega)).trans (h.owners r hr), fun r => (e 0x1500 _ (by omega) (by omega)).trans (h.words r)⟩

/-! ### One attempt -/

theorem dim_of {s : MachineState} {gd : GoodDigest} (h : DigMem s gd) : DigestInMem s gd := ⟨h.pos, h.leaf, h.own0, h.uLog, h.leaves, h.owners, h.words⟩

def attemptCode : List (BitVec 32) :=
  [0x00000013#32, 0x00000013#32, 0x7ad010ef#32, 0x0a051063#32, 0x06c0006f#32]

def countCode : List (BitVec 32) := [
  0x00000913#32, 0x000249b7#32, 0x00899993#32, 0x00000a13#32, 0x34060a93#32,
  0x007402b7#32, 0x0002b023#32, 0x0002b423#32, 0x0002b823#32, 0x0002bc23#32,
  0x0202b023#32, 0xe8dff06f#32]

/-- The signer entry jumps to the counter reset and calls the packing signer. -/
structure MainCode : Prop where
  jump : CodeAt signImage (mP 74) [0x15c0006f#32]
  call : CodeAt signImage (mP 156) attemptCode
  init : CodeAt signImage (mP 161) countCode

theorem mainCode : MainCode :=
  ⟨CodeAt.sub codeAt_SG_sg_start 74 1 (by decide),
   CodeAt.sub codeAt_SG_sg_start 156 5 (by decide),
   CodeAt.sub codeAt_SG_sg_start 161 12 (by decide)⟩

shrincs_block enterBlock := symRun {} (attemptCode.take 3) (mP 156) 60
shrincs_block checkBlock := symRun {} ((attemptCode.drop 3).take 1) (mP 159) 60
shrincs_block retryBlock := symRun {} ((attemptCode.drop 4).take 1) (mP 160) 60

theorem enter (img : MainCode) (s : MachineState) (p : s.pc = mP 156) :
    ∃ t, Steps signImage s 3 3 t ∧ t.pc = SG_PC_ht_sign ∧ t.getReg .x1 = mP 159 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound enterBlock (CodeAt.sub img.call 0 3 (by decide)) s p trivial,
    rfl,rfl,SymState.regsPreserved rfl s _,fun _ => rfl⟩

def Won (t : MachineState) (sig : Sig) : Prop := t.pc = mP 199 ∧ readBuffer t 80 S_BYTES = sig

theorem win (img : MainCode) {s : MachineState} {sig : Sig} (p : s.pc = mP 159)
    (x : s.getReg .x10 = 1#64) (b : readBuffer s 80 S_BYTES = sig) :
    ∃ t, Steps signImage s 1 1 t ∧ Won t sig := by
  refine ⟨_,symRun_sound checkBlock (CodeAt.sub img.call 3 1 (by decide)) s p trivial,?_,b⟩
  simp only [Result.toState_pc,checkBlock.res,E.eval,x]; rfl

theorem lose (img : MainCode) {s : MachineState} (p : s.pc = mP 159) (x : s.getReg .x10 = 0#64) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = mP 187 ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have a := symRun_sound checkBlock (CodeAt.sub img.call 3 1 (by decide)) s p trivial
  have q : (checkBlock.res.toState s).pc = mP 160 := by
    simp only [Result.toState_pc,checkBlock.res,E.eval,x]; rfl
  exact ⟨_,a.trans (symRun_sound retryBlock (CodeAt.sub img.call 4 1 (by decide)) _ q trivial),
    rfl,fun r => by cases r <;> rfl,fun _ => rfl⟩

open Retry

theorem restart (img : MainCode) {s t : MachineState} {seed : BitVec 128} {msg : Message}
    {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < M_FTS) (hj : rej ≤ 25)
    {c : PrefixCache} (ch : PrefixAt t (rej+1) c) (pc : t.pc = mP 159) (x : t.getReg .x10 = 0#64)
    (r : RegsPreserved callerClob s t) (m : ∀ a, Prot a.toNat → t.getMem a = s.getMem a) :
    ∃ v k, k ≤ 19 ∧ Steps signImage t k k v ∧ PrefixAt v (rej+1) c ∧
      Cont v seed msg t3 r0 trial rej c.bad3 c.bad2 := by
  obtain ⟨u,st,pu,reg,mem⟩ := lose img pc x
  have f := h.fx.frame m
  have e : Env u seed msg t3 r0 trial rej c.bad3 c.bad2 := by
    refine ⟨f.frame fun a _ => mem a,?_,?_,?_⟩
    · exact (cacheFrame ch (t:=u) (fun a _ => mem a)).b3
    · exact (cacheFrame ch (t:=u) (fun a _ => mem a)).b2
    · obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h.rg
      constructor <;> rw [reg,r _ (by decide)] <;> assumption
  obtain ⟨v,k,hk,step,keep,q⟩ := inc_run u pu e ht hj
  exact ⟨v,2+k,by omega,st.trans step,cacheFrame ch (fun a ha => (keep a ha).trans (mem a)),q⟩

abbrev ATT_S : Nat := 1000000000
abbrev ATT_C : Nat := 1969765127

def AttemptPost (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal)
    (trial rej : Nat) (t : MachineState) (r : PrefixCache ⊕ Sig) (c : ExecCost) : Prop :=
  match r with
  | .inl cache => c.cycles ≤ ATT_C ∧ PrefixAt t (rej+1) cache ∧
      Cont t seed msg t3 r0 trial rej cache.bad3 cache.bad2
  | .inr sig => c.cycles ≤ ATT_C + 80000 ∧ Won t sig

set_option maxHeartbeats 1200000 in
theorem att_run (img : MainCode) (HS : SparseHtSignSpec) (s : MachineState) (hpc : s.pc = mP 131)
    {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {cache : PrefixCache}
    (h : Env s seed msg t3 r0 trial rej cache.bad3 cache.bad2) (ch : PrefixAt s rej cache)
    (ht : trial < M_FTS) (hj : rej ≤ 25) (ans : BitVec 256) (gd : GoodDigest) (cr : Nat)
    (ho : HoutAt s ans) (hD : decodeHMsg ans = some (gd, cr))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) (free : cache.banned gd.pos = false) :
    SimRun signImage s (signAttemptS searchP (againU fullUP) seed t3 (rAtM r0 trial) gd cache)
      ATT_S (AttemptPost seed msg t3 r0 trial rej) := by
  have limit : M_FTS = 37748736 := rfl
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have hU : ADDR_UB = 0x4900 := rfl
  have hu := uLog_le gd.pos
  have lt3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
  obtain ⟨u1, k1, hk1, s1, p1, v1, v12, v13, v24, v25, w0, w1, wc, r1, m1⟩ := pre_run s hpc h.rg (by omega) h.fx.top lt3 h12 h13
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m1
  obtain ⟨u2, k2, y2, hk2, hy2, s2, ⟨p2, r2, m2⟩, dg2⟩ := decodeHmsgFields_spec codeAt_SG_decode_hmsg_fields u1 p1 ans gd cr
    (fun i hi => (m1 _ (by rw [show ADDR_HOUT = BitVec.ofNat 64 0x1040 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (ho i hi))
    (h.fx.mt.keep fun n _ hn => m1 _ (by rw [bv_ofNat_toNat_of_lt hn]; omega)) hD v12 v13
  simp only [MemEqOutside, digestRange, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  rw [v1] at p2
  obtain ⟨u3,s3,p3,q3,r3,m3⟩ := enter img u2 (p2.trans (by decide))
  have R3 : RegsPreserved callerClob u1 u3 := (r2.mono (c₂ := callerClob) (by decide)).trans r3 (fun _ h => h) (by decide)
  have e3 : Env u3 seed msg t3 r0 trial rej cache.bad3 cache.bad2 := h.frame (r1.trans R3 (fun _ h => h) (by decide)) fun a ha => by
    unfold Prot at ha; rw [m3, m2 a (by omega), m1 a (by omega)]
  have d3 : DigestInMem u3 gd := (dim_of (digMem_of dg2)).frame fun a _ => m3 a
  have M3 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x10a0 → u3.getMem a = u1.getMem a := fun a ha => by rw [m3, m2 a (by omega)]
  have sp3 : (u3.getReg .x2).toNat = 0xffe4f0 := by rw [e3.rg.x2]; rfl
  have ch3 := cacheFrame ch (t:=u3) (by intro a ha; rw [m3,m2 a (by omega),m1 a (by omega)])
  have w3 : W2At u3 ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1 :=
    ⟨(M3 _ (by decide)).trans wc.1,(M3 _ (by decide)).trans wc.2⟩
  have H := HS u3 seed t3 gd (rAtM r0 trial) rej cache p3 e3.fx.ro e3.fx.tb d3 e3.fx.sd
    e3.fx.lv e3.fx.cache e3.fx.dp (by unfold StackSign StackMS MEMORY_BYTES; omega) (by omega)
    ((M3 _ (by decide)).trans w0) ((M3 _ (by decide)).trans w1) w3 e3.rg.x20 hj ch3 free
  refine srun (m := attemptOwn+attemptBlocks+80000+19) ((s1.trans s2).trans s3) ?_
    (by unfold ATT_S attemptOwn attemptBlocks; omega)
  refine (H.then_steps_var (M:=19) ?_)
  rintro t r c ⟨⟨pt,rt,mt⟩,res⟩ _
  rw [q3] at pt
  cases r with
  | inl ch' =>
    obtain ⟨x,ct,hc⟩ := res
    have mem : ∀ a, Prot a.toNat → t.getMem a = u3.getMem a := by
      intro a ha
      have := (record_room (i:=rej) hj).2.2.2.2.2.2
      apply mt
      simp only [stk,sp3,hA,hU,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      unfold Prot at ha; omega
    obtain ⟨v,k,hk,st,c',q⟩ := restart img e3 ht hj ct (pt.trans (by decide)) x rt mem
    refine ⟨k,k,v,hk,st,?_,c',q⟩
    obtain ⟨a,b⟩ := hc
    unfold ORACLE_QUERY_RISCV_CYCLES attemptOwn at a
    unfold attemptBlocks at b
    simp only [ExecCost.add,ATT_C]; omega
  | inr sig =>
    obtain ⟨x,b,hc⟩ := res
    obtain ⟨v,st,q⟩ := win img (pt.trans (by decide)) x b
    refine ⟨1,1,v,by decide,st,?_,q⟩
    obtain ⟨a,b⟩ := hc
    unfold ORACLE_QUERY_RISCV_CYCLES attemptOwn at a
    unfold attemptBlocks at b
    simp only [ExecCost.add,ATT_C]; omega
abbrev LOOP_STEPS (fuel rej : Nat) : Nat := fuel * 100 + (26 - rej) * ATT_S
abbrev LOOP_CYC (fuel rej : Nat) : Nat := fuel * 260 + (26 - rej) * ATT_C + 80000

/-- Where the loop stands with `fuel` digests left. -/
def Head (s : MachineState) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal) (fuel trial rej : Nat) (cache : PrefixCache) : Prop :=
  if fuel = 0 then s.pc = mP 195 else s.pc = mP 93 ∧ Env s seed msg t3 r0 trial rej cache.bad3 cache.bad2 ∧ BufAt s msg ∧ PrefixAt s rej cache

def LoopPost (K : Nat) (t : MachineState) (o : Option Sig) (c : ExecCost) : Prop := c.cycles ≤ K ∧
  match o with
  | none => t.pc = mP 195
  | some sig => Won t sig

/-- **The whole search**: at most `fuel` digests and `26 - rej` attempts. -/
theorem loop_run {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} (img : MainCode) (HS : SparseHtSignSpec) : ∀ fuel trial rej cache s, trial + fuel = M_FTS → rej ≤ 25 →
    Head s seed msg t3 r0 fuel trial rej cache →
    SimRun signImage s (signLoopS searchP (againU fullUP) seed msg t3 r0 fuel trial rej cache) (LOOP_STEPS fuel rej) (LoopPost (LOOP_CYC fuel rej)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro trial rej cache s _ _ hs
    exact sdone (Steps.refl s) ⟨Nat.zero_le _, hs⟩ (Nat.zero_le _)
  | succ fuel ih =>
    intro trial rej cache s hf hj hs
    obtain ⟨hpc, h, hb, ch⟩ : s.pc = mP 93 ∧ _ := hs
    have ht : trial < M_FTS := by omega
    have skip : ∀ t c, t.pc = mP 193 → Env t seed msg t3 r0 trial rej cache.bad3 cache.bad2 → BufAt t msg → PrefixAt t rej cache → c.cycles ≤ 239 →
        SimRun signImage t (signLoopS searchP (againU fullUP) seed msg t3 r0 fuel (trial + 1) rej cache) (2 + LOOP_STEPS fuel rej) (fun u o c' => LoopPost (LOOP_CYC (fuel + 1) rej) u o (ExecCost.add c c')) := by
      intro t c p e b ct hc
      obtain ⟨u, s1, p1, v1, r1, m1⟩ := next_run t p ht e.rg.x18 e.rg.x19
      refine srun s1 ((ih (trial + 1) rej cache u (by omega) hj ?_).conseq le_rfl ?_) le_rfl
      · unfold Head
        by_cases h0 : fuel = 0
        · rw [if_pos h0]; rwa [if_neg (by omega)] at p1
        · rw [if_neg h0]; rw [if_pos (by omega)] at p1
          have q : ∀ r, r ≠ Reg.x18 → u.getReg r = t.getReg r := fun r hr => r1 r (by simpa using hr)
          exact ⟨p1, ⟨e.fx.frame fun a _ => m1 a, e.m3.frame (by decide) fun a _ _ => m1 a, e.m2.frame (by decide) fun a _ _ => m1 a,
            ⟨(q _ (by decide)).trans e.rg.x2, (q _ (by decide)).trans e.rg.x8, (q _ (by decide)).trans e.rg.x9, v1, (q _ (by decide)).trans e.rg.x19, (q _ (by decide)).trans e.rg.x20,
              (q _ (by decide)).trans e.rg.x21, (q _ (by decide)).trans e.rg.x22, (q _ (by decide)).trans e.rg.x23⟩⟩, b.frame fun a _ => m1 a, cacheFrame ct (fun a _ => m1 a)⟩
      · rintro v o c' ⟨h1, h2⟩ _
        refine ⟨?_, h2⟩
        simp only [ExecCost.add, LOOP_CYC] at h1 ⊢; omega
    unfold signLoopS
    refine sbind (m₂ := 2 + LOOP_STEPS fuel rej) (try_run s hpc h hb ht) ?_ (by simp only [LOOP_STEPS]; omega)
    rintro t ans c ⟨hV, e, b, m, hc⟩

    have ct := cacheFrame ch m
    unfold Verdict at hV
    cases hd : decodeHMsgTarget (tgt t3) ans with
    | none => rw [hd] at hV; exact skip t c hV e b ct hc
    | some gd =>
      rw [hd] at hV
      dsimp only at hV ⊢
      unfold PrefixCache.banned
      by_cases hm : (cache.bad3.contains gd.pos.lf3.val || cache.bad2.contains (gd.pos.lf3.val,gd.pos.lf2.val)) = true
      · rw [if_pos hm] at hV ⊢; exact skip t c hV e b ct hc
      rw [if_neg hm] at hV ⊢
      obtain ⟨p,ho,⟨cr,hD⟩,h12,h13⟩ := hV
      refine sbind (m₂ := LOOP_STEPS fuel (rej + 1))
        (att_run img HS t p e ct ht hj ans gd cr ho hD h12 h13 (by simpa [PrefixCache.banned] using hm)) ?_
        (by simp only [LOOP_STEPS,ATT_S]; omega)
      rintro u r c2 hr
      cases r with
      | inr sig =>
        obtain ⟨hc2,q⟩ := hr
        exact sdone (Steps.refl u) ⟨by simp only [ExecCost.add,LOOP_CYC,ATT_C] at hc2 ⊢; omega,q⟩ (Nat.zero_le _)
      | inl c' =>
        obtain ⟨hc2,ch',hr⟩ := hr
        dsimp only
        unfold Cont at hr
        by_cases hR : rej + 1 > REJ_CAP
        · rw [if_pos (Or.inl hR)] at hr; rw [if_pos hR]
          exact sdone (Steps.refl u) ⟨by simp only [ExecCost.add,LOOP_CYC,ATT_C] at hc2 ⊢; omega,hr⟩ (Nat.zero_le _)
        rw [if_neg hR]
        refine (ih (trial+1) (rej+1) c' u (by omega) (by unfold REJ_CAP at hR; omega) ?_).conseq le_rfl ?_
        · unfold Head
          by_cases h0 : fuel = 0
          · rw [if_pos h0]; rwa [if_pos (Or.inr (by omega))] at hr
          · rw [if_neg h0]; rw [if_neg (by omega)] at hr
            exact ⟨hr.1,hr.2.1,hr.2.2,ch'⟩
        · rintro v o c' ⟨h1,h2⟩ _
          refine ⟨?_,h2⟩
          simp only [ExecCost.add,LOOP_CYC,ATT_C] at h1 hc2 ⊢; omega

/-! ### Hybrid Cold + `TopRun` Attempt Wrapper -/

section HybridAttempt

open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgColdLib

theorem enter_cold (img : MainCode) (s : MachineState) (p : s.pc = mP 156) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SG_PC_ht_sign ∧ t.getReg .x1 = mP 159 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, symRun_cold_sound enterBlock (CodeAt.sub img.call 0 3 (by decide)) s p
    (by simp [Result.obligsSafe, enterBlock.res, Oblig.allSafe]),
    rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

theorem win_cold (img : MainCode) {s : MachineState} {sig : Sig} (p : s.pc = mP 159)
    (x : s.getReg .x10 = 1#64) (b : readBuffer s 80 S_BYTES = sig) :
    ∃ t, ColdSteps s 1 1 t ∧ Won t sig := by
  refine ⟨_, symRun_cold_sound checkBlock (CodeAt.sub img.call 3 1 (by decide)) s p
    (by simp [Result.obligsSafe, checkBlock.res, Oblig.allSafe]), ?_, b⟩
  simp only [Result.toState_pc, checkBlock.res, E.eval, x]; rfl

theorem lose_cold (img : MainCode) {s : MachineState} (p : s.pc = mP 159) (x : s.getReg .x10 = 0#64) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = mP 187 ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have a := symRun_cold_sound checkBlock (CodeAt.sub img.call 3 1 (by decide)) s p
    (by simp [Result.obligsSafe, checkBlock.res, Oblig.allSafe])
  have q : (checkBlock.res.toState s).pc = mP 160 := by
    simp only [Result.toState_pc, checkBlock.res, E.eval, x]; rfl
  exact ⟨_, a.trans (symRun_cold_sound retryBlock (CodeAt.sub img.call 4 1 (by decide)) _ q
    (by simp [Result.obligsSafe, retryBlock.res, Oblig.allSafe])),
    rfl, fun r => by cases r <;> rfl, fun _ => rfl⟩

theorem restart_cold (img : MainCode) {s t : MachineState} {seed : BitVec 128} {msg : Message}
    {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : Env s seed msg t3 r0 trial rej b3 b2) (ht : trial < M_FTS) (hj : rej ≤ 25)
    {c : PrefixCache} (ch : PrefixAt t (rej+1) c) (pc : t.pc = mP 159) (x : t.getReg .x10 = 0#64)
    (r : RegsPreserved callerClob s t) (m : ∀ a, Prot a.toNat → t.getMem a = s.getMem a) :
    ∃ v k, k ≤ 19 ∧ ColdSteps t k k v ∧ PrefixAt v (rej+1) c ∧
      Cont v seed msg t3 r0 trial rej c.bad3 c.bad2 := by
  obtain ⟨u, st, pu, reg, mem⟩ := lose_cold img pc x
  have f := h.fx.frame m
  have e : Env u seed msg t3 r0 trial rej c.bad3 c.bad2 := by
    refine ⟨f.frame fun a _ => mem a, ?_, ?_, ?_⟩
    · exact (cacheFrame ch (t := u) (fun a _ => mem a)).b3
    · exact (cacheFrame ch (t := u) (fun a _ => mem a)).b2
    · obtain ⟨a, b, c, d, e, f, g, i, j⟩ := h.rg
      constructor <;> rw [reg, r _ (by decide)] <;> assumption
  obtain ⟨v, k, hk, step, keep, q⟩ := inc_run_cold u pu e ht hj
  exact ⟨v, 2 + k, by omega, st.trans step, cacheFrame ch (fun a ha => (keep a ha).trans (mem a)), q⟩

/-- Per-attempt signing contract lifted to `TopRun` (allowing direct-to-`VM_FETCH` hot routines). -/
def SparseHtSignSpecTopAt (attOwn attPack attSteps : Nat) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (t3 : Scheme.Top) (gd : GoodDigest)
    (r : MRVal) (n : Nat) (cache : PrefixCache), s.pc = SG_PC_ht_sign →
    RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed → TopTreeAt s t3 →
    SparseCacheAt s t3 → (∀ l < 4, DpInMem s (dpA l) (htW l) (htV l)) →
    StackSignSafe s 640 → (s.getReg .x2).toNat ≤ RO_MS →
    s.getMem ADDR_R97 = r.extractLsb' 0 64 → s.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64 →
    W2At s ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1 →
    s.getReg .x20 = BitVec.ofNat 64 n → n ≤ REJ_CAP → Retry.PrefixAt s n cache → cache.banned gd.pos = false →
    TopRun s (signAttemptS searchP (againU fullUP) seed t3 r gd cache)
      attSteps (fun t out c =>
      Ret s t callerClob [(80, 2856), (0x1000, 0x1060), (0x1070, 0x1090), (0x10a0, 0x10e0),
        (0x1240, 0x1310), (0x1360, 0x1378), (0x1600, 0x1780), (0x1800, 0x1fd0),
        (0x2000, 0x3540), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x4500, 0x4540),
        (ADDR_UB, ADDR_UB + 0xb8), (0x5c00, 0x6328), (0x5c200, 0x5c600),
        (0x60000, 0x87400), (0xa0000, 0xf0000), (0x100000, 0x750000),
        (0x800000, Retry.base (n + 1)), stk s 640] ∧
      match out with
      | .inl cache' => t.getReg .x10 = 0#64 ∧ Retry.PrefixAt t (n + 1) cache' ∧ Cost c attOwn attemptBlocks
      | .inr sig => t.getReg .x10 = 1#64 ∧ readBuffer t 80 S_BYTES = sig ∧ Cost c (attOwn + attPack) attemptBlocks)

def AttemptPostTop (attC attPack : Nat) (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal)
    (trial rej : Nat) (t : MachineState) (r : PrefixCache ⊕ Sig) (c : ExecCost) : Prop :=
  match r with
  | .inl cache => c.cycles ≤ attC ∧ PrefixAt t (rej+1) cache ∧
      Cont t seed msg t3 r0 trial rej cache.bad3 cache.bad2
  | .inr sig => c.cycles ≤ attC + attPack ∧ Won t sig

set_option maxHeartbeats 1200000 in
theorem att_run_top (img : MainCode) {attOwn attPack attSteps : Nat}
    (HS : SparseHtSignSpecTopAt attOwn attPack attSteps) (s : MachineState) (hpc : s.pc = mP 131)
    {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {trial rej : Nat} {cache : PrefixCache}
    (h : Env s seed msg t3 r0 trial rej cache.bad3 cache.bad2) (ch : PrefixAt s rej cache)
    (ht : trial < M_FTS) (hj : rej ≤ 25) (ans : BitVec 256) (gd : GoodDigest) (cr : Nat)
    (ho : HoutAt s ans) (hD : decodeHMsg ans = some (gd, cr))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) (free : cache.banned gd.pos = false) :
    TopRun s (signAttemptS searchP (againU fullUP) seed t3 (rAtM r0 trial) gd cache)
      (attSteps + 12000)
      (AttemptPostTop (attOwn + attemptBlocks * ORACLE_QUERY_RISCV_CYCLES + 12000) attPack seed msg t3 r0 trial rej) := by
  have limit : M_FTS = 37748736 := rfl
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have hB : MS_TAB_END = 0xdd3000 := rfl
  have hA : MS_STATE = 0x110000 := rfl
  have hU : ADDR_UB = 0x4900 := rfl
  have hu := uLog_le gd.pos
  have lt3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
  obtain ⟨u1, k1, hk1, s1, p1, v1, v12, v13, v24, v25, w0, w1, wc, r1, m1⟩ :=
    pre_run_cold s hpc h.rg (by omega) h.fx.top lt3 h12 h13
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m1
  obtain ⟨u2, k2, y2, hk2, hy2, s2, ⟨p2, r2, m2⟩, dg2⟩ := decodeHmsgFields_cold u1 p1 ans gd cr
    (fun i hi => (m1 _ (by rw [show ADDR_HOUT = BitVec.ofNat 64 0x1040 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (ho i hi))
    (h.fx.mt.keep fun n _ hn => m1 _ (by rw [bv_ofNat_toNat_of_lt hn]; omega)) hD v12 v13
  simp only [MemEqOutside, CodeW.Dig.M.digestRange, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  rw [v1] at p2
  obtain ⟨u3, s3, p3, q3, r3, m3⟩ := enter_cold img u2 (p2.trans (by decide))
  have R3 : RegsPreserved callerClob u1 u3 := (r2.mono (c₂ := callerClob) (by decide)).trans r3 (fun _ h => h) (by decide)
  have e3 : Env u3 seed msg t3 r0 trial rej cache.bad3 cache.bad2 := h.frame (r1.trans R3 (fun _ h => h) (by decide)) fun a ha => by
    unfold Prot at ha; rw [m3, m2 a (by omega), m1 a (by omega)]
  have d3 : DigestInMem u3 gd := (dim_of (digMem_of dg2)).frame fun a _ => m3 a
  have M3 : ∀ a : Word, 0x1060 ≤ a.toNat ∧ a.toNat < 0x10a0 → u3.getMem a = u1.getMem a := fun a ha => by rw [m3, m2 a (by omega)]
  have sp3 : (u3.getReg .x2).toNat = 0xffe4f0 := by rw [e3.rg.x2]; rfl
  have ch3 := cacheFrame ch (t := u3) (by intro a ha; rw [m3, m2 a (by omega), m1 a (by omega)])
  have w3 : W2At u3 ADDR_CARRY (authTopStrip (topSib t3 gd.pos.lf3.val)).1 :=
    ⟨(M3 _ (by decide)).trans wc.1, (M3 _ (by decide)).trans wc.2⟩
  have hspSafe : StackSignSafe u3 640 := by
    refine ⟨by unfold StackSign StackMS MEMORY_BYTES; rw [sp3]; decide, ?_⟩
    rw [sp3]; unfold VM_HI; decide
  have H := HS u3 seed t3 gd (rAtM r0 trial) rej cache p3 e3.fx.ro e3.fx.tb d3 e3.fx.sd
    e3.fx.lv e3.fx.cache e3.fx.dp hspSafe (by omega)
    ((M3 _ (by decide)).trans w0) ((M3 _ (by decide)).trans w1) w3 e3.rg.x20 hj ch3 free
  have Hpost := H.then_steps_var (M := 19) (Q := fun v r c =>
      match r with
      | .inl cache' => c.cycles ≤ attOwn + attemptBlocks * ORACLE_QUERY_RISCV_CYCLES + 399 ∧
          PrefixAt v (rej + 1) cache' ∧ Cont v seed msg t3 r0 trial rej cache'.bad3 cache'.bad2
      | .inr sig => c.cycles ≤ attOwn + attPack + attemptBlocks * ORACLE_QUERY_RISCV_CYCLES + 21 ∧ Won v sig) ?_
  · refine (TopRun.steps_then ((s1.trans s2).trans s3) Hpost).conseq (by omega) ?_
    rintro v r c ⟨c0, c1, _, hc0c, _, _, hpost, _, rfl⟩ _
    cases r with
    | inl cache' =>
      obtain ⟨hc1, hch, hcont⟩ := hpost
      refine ⟨?_, hch, hcont⟩
      simp only [ExecCost.add] at *; omega
    | inr sig =>
      obtain ⟨hc1, hwon⟩ := hpost
      refine ⟨?_, hwon⟩
      simp only [ExecCost.add] at *; omega
  · rintro t r c ⟨⟨pt, rt, mt⟩, res⟩ _
    rw [q3] at pt
    cases r with
    | inl ch' =>
      obtain ⟨x, ct, hc⟩ := res
      have mem : ∀ a, Prot a.toNat → t.getMem a = u3.getMem a := by
        intro a ha
        have := (record_room (i := rej) hj).2.2.2.2.2.2
        apply mt
        simp only [stk, sp3, hA, hU, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        unfold Prot at ha; omega
      obtain ⟨v, k, hk, st, c', q⟩ := restart_cold img e3 ht hj ct (pt.trans (by decide)) x rt mem
      refine ⟨k, k, v, hk, st, fun hk' hc' _ hhc' => ⟨?_, c', q⟩⟩
      obtain ⟨a, b⟩ := hc
      have hmul := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES b
      unfold ORACLE_QUERY_RISCV_CYCLES at *
      simp only [ExecCost.add]; omega
    | inr sig =>
      obtain ⟨x, b, hc⟩ := res
      obtain ⟨v, st, q⟩ := win_cold img (pt.trans (by decide)) x b
      refine ⟨1, 1, v, by decide, st, fun hk' hc' _ hhc' => ⟨?_, q⟩⟩
      obtain ⟨a, bb⟩ := hc
      have hmul := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES bb
      unfold ORACLE_QUERY_RISCV_CYCLES at *
      simp only [ExecCost.add]; omega

end HybridAttempt

end ShrincsGolfCandidate.S2769.Machine.SgTop
