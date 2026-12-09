import ShrincsGolfCandidate.M167_2832.SmallKeygen.Support
import ShrincsGolfCandidate.M167_2832.Machine.PisStartsProof

/-! 608-byte depth-first key generation for S 2802: radices `143`, `135`, real leaves with one repeat call,
    Method P2 pad subtrees and node repeat calls `htNodeExtra`. -/

namespace ShrincsGolfCandidate.M167_2832.SmallKeygen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832 ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.PisStartsProof
open ShrincsGolfCandidate.M167_2832.Scheme (hQuery)


set_option maxRecDepth 8192
set_option maxHeartbeats 220000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

private abbrev image := compactImage
private abbrev loaded (sk : SecretKey) := initialState compactSubmission .keygen sk

-- Bound only the charged steps and cycles. The simulation also tracks the exact oracle
-- compression and query counts along every branch.
private structure Run {α : Type} (s : MachineState) (p : OracleComp HashSpec α) (steps cycles : Nat)
    (Post : MachineState → α → Prop) : Prop where
  sim : SimRun image s p steps (fun t a c => Post t a ∧ c.cycles ≤ cycles)

private theorem Run.weaken {α : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {k c k' c' : Nat} {P Q : MachineState → α → Prop} (r : Run s p k c P)
    (hk : k ≤ k') (hc : c ≤ c') (post : ∀ t a, P t a → Q t a) :
    Run s p k' c' Q :=
  ⟨r.sim.conseq hk fun t a _ h _ => ⟨post t a h.1, h.2.trans hc⟩⟩

private theorem Run.bind {α β : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {q : α → OracleComp HashSpec β} {k c k' c' : Nat} {P : MachineState → α → Prop}
    {Q : MachineState → β → Prop} (r : Run s p k c P)
    (next : ∀ t a, P t a → Run t (q a) k' c' Q) :
    Run s (p >>= q) (k + k') (c + c') Q := by
  refine ⟨(SimRun.bind r.sim (fun t a _ hp _ => (next t a hp.1).sim)).conseq le_rfl ?_⟩
  rintro t b _ ⟨u, a, cost, cost', ⟨_, hc⟩, _, ⟨hp, hc'⟩, _, rfl⟩ _
  exact ⟨hp, Nat.add_le_add hc hc'⟩

private theorem Run.map {α β : Type} {s : MachineState} {p : OracleComp HashSpec α}
    {k c : Nat} {P : MachineState → α → Prop} (r : Run s p k c P) (f : α → β) :
    Run s (f <$> p) k c (fun t b => ∃ a, P t a ∧ b = f a) := by
  refine ⟨(SimRun.map f r.sim).conseq le_rfl ?_⟩
  rintro t b _ ⟨a, ⟨hp, hc⟩, rfl⟩ _
  exact ⟨⟨a, hp, rfl⟩, hc⟩

private theorem Run.pre {α : Type} {s t : MachineState} {p : OracleComp HashSpec α}
    {k c k' c' : Nat} {P : MachineState → α → Prop} (h : Steps image s k c t)
    (r : Run t p k' c' P) : Run s p (k + k') (c + c') P := by
  refine ⟨(SimRun.steps_then h r.sim).conseq le_rfl ?_⟩
  rintro u a _ ⟨cost, ⟨hp, hc⟩, _, rfl⟩ _
  exact ⟨hp, Nat.add_le_add_left hc c⟩

private theorem Run.done {α : Type} {s t : MachineState} {k c : Nat}
    (a : α) (h : Steps image s k c t) : Run s (pure a) k c (fun u b => u = t ∧ b = a) := by
  refine ⟨(SimRun.of_steps_val a h).conseq le_rfl ?_⟩
  rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
  exact ⟨⟨rfl, rfl⟩, le_rfl⟩

private theorem Run.hash {s : MachineState} {q : Query}
    (fetchCall : fetch image s = some (.base .ECALL)) (service : s.getReg .x5 = 0#64)
    (valid : hashArgumentsValid s = true) (packet : hashInput s = q) :
    Run s (hQuery q) 1 (130 * q.blocks) (fun t a => t = writeHash s a) := by
  refine ⟨(SimRun.of_hash fetchCall service valid packet).conseq le_rfl ?_⟩
  rintro _ _ _ ⟨rfl, rfl⟩ _
  exact ⟨rfl, le_rfl⟩

private def pin (σ : SymState) (r : Reg) (v : Word) : SymState :=
  { σ with regs := σ.regs.set r (.c v) }

private theorem pin_entry {σ : SymState} {s : MachineState} {pc : Word} {r : Reg} {v : Word}
    (he : σ.toState s pc = s) (hr : s.getReg r = v) :
    (pin σ r v).toState s pc = s := by
  unfold pin
  rw [← SymState.toState_setReg, he]
  by_cases zero : r = .x0
  · subst r; rfl
  · rw [setReg_of_ne _ _ zero]
    apply MachineState.ext' <;> try rfl
    funext j
    by_cases h : j = r
    · subst j
      simp only [if_pos rfl]
      rw [← hr]
      cases r <;> simp_all [MachineState.getReg, E.eval]
    · simp [h]

private theorem entry (s : MachineState) {pc : Word} (h : s.pc = pc) :
    SymState.init.toState s pc = s := h ▸ SymState.init_toState s

private theorem path_steps {cfg : Config} {stop start : Word} {fuel : Nat} {σ : SymState}
    {s : MachineState} {r : Result}
    (h : pathRun cfg image stop fuel start σ = some r)
    (valid : r.obligs s) (ent : σ.toState s start = s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  simpa only [ent] using
    (pathRun_sound cfg image stop s _ _ _ _ h ((Oblig.all_iff s _).mp valid)).1

private theorem path_ecall {cfg : Config} {stop start : Word} {fuel : Nat} {σ : SymState}
    {s : MachineState} {r : Result}
    (h : pathRun cfg image stop fuel start σ = some r)
    (valid : r.obligs s) (e : r.stop = .ecall) :
    fetch image (r.toState s) = some (.base .ECALL) :=
  (pathRun_sound cfg image stop s _ _ _ _ h ((Oblig.all_iff s _).mp valid)).2.2 e

private theorem block_steps {image : Image} {cfg : Config} {start : Word} {fuel : Nat}
    {σ : SymState} {r : Result} {s : MachineState}
    {code : List (BitVec 32)} (run : symRunAux cfg code start fuel σ = some r)
    (location : CodeAt image start code) (obl : r.obligs s)
    (ent : σ.toState s start = s) :
    Steps image s r.steps r.cycles (r.toState s) := by
  simpa only [ent] using
    (symRunAux_sound cfg image s _ _ _ _ _ run location ((Oblig.all_iff s _).mp obl)).1

private theorem atPC (pc : Word) (i : Nat) (h : pc.toNat = 0x1000 + 4 * i) (hi : i ≤ 151) :
    CodeAt image pc (compactCode.drop i) := by
  have len : compactCode.length = 152 := rfl
  change _ ∧ _ ∧ _ ∧ compactCode.drop i <+: compactCode.drop _
  rw [h, show (0x1000 + 4 * i - 0x1000) / 4 = i by omega]
  exact ⟨by omega, by omega, by rw [List.length_drop, len]; omega, List.prefix_rfl⟩

private def gp := pin SymState.init .x3 0x3000
private def response := pin SymState.init .x12 0x3200

shrincs_block setup := pathRun {} image 0x1014 20 0x1000 SymState.init
shrincs_block rootReq := pathRun {} image 0 4 0x1250 SymState.init
shrincs_block rootFin := pathRun {} image 0 8 0x1258 SymState.init
shrincs_block treeBranch := symRunAux {} (compactCode.drop 5) 0x1014 1 SymState.init
shrincs_block padTest := symRunAux {} (compactCode.drop 6) 0x1018 2 SymState.init
shrincs_block left := pathRun {} image 0x1014 8 0x1020 SymState.init
shrincs_block right := pathRun {} image 0x1014 8 0x1030 SymState.init
shrincs_block mergeIn := pathRun {} image 0x104c 8 0x1040 SymState.init
shrincs_block merge := pathRun {} image 0x1070 16 0x104c gp
shrincs_block mergeBranch := symRunAux {} (compactCode.drop 28) 0x1070 1 SymState.init
shrincs_block mergeTail := pathRun {} image 0x11fc 8 0x1078 SymState.init
shrincs_block pad := pathRun {} image 0 16 0x1084 gp
shrincs_block padAfter := pathRun {} image 0x104c 16 0x10a4 gp
shrincs_block leaf := pathRun {} image 0x10d0 8 0x10c0 gp
shrincs_block prf0 := pathRun {} image 0 16 0x10d0 gp
shrincs_block prf1Req := pathRun {} image 0 12 0x10e4 (pin gp .x12 0x3400)
shrincs_block prf1Done := pathRun {} image 0x10fc 4 0x10f8 gp
shrincs_block hornerInit := pathRun {} image 0x110c 8 0x10fc gp
shrincs_block gfmulInit := pathRun {} image 0x1118 8 0x110c SymState.init
shrincs_block gfmulBit := symRunAux {} (compactCode.drop 70) 0x1118 2 SymState.init
shrincs_block gfmulXor := pathRun {} image 0x1128 4 0x1120 SymState.init
shrincs_block gfmulStep := pathRun {} image 0x1148 16 0x1128 SymState.init
shrincs_block gfmulLoopBr := symRunAux {} (compactCode.drop 82) 0x1148 1 SymState.init
shrincs_block hornerXor := pathRun {} image 0x1158 10 0x114c SymState.init
shrincs_block hornerLoopBr := symRunAux {} (compactCode.drop 86) 0x1158 1 SymState.init
shrincs_block finishChains := symRunAux {} (compactCode.drop 121) 0x11e4 1 SymState.init
shrincs_block compressFull := pathRun {} image 0 16 0x11e8 (pin gp .x10 0x400)
shrincs_block leafTail := pathRun {} image 0x11fc 4 0x11f4 SymState.init
shrincs_block fin1 := pathRun {} image 0 24 0x11fc (pin response .x30 1)
shrincs_block fin2 := pathRun {} image 0 24 0x11fc (pin response .x30 2)
shrincs_block finNext := pathRun {} image 0 8 0x122c (pin (pin SymState.init .x30 2) .x10 0x31f0)
shrincs_block finLast := pathRun {} image 0x124c 16 0x122c (pin response .x30 1)

shrincs_block chain := pathRun {} image 0x1164 16 0x115c SymState.init
shrincs_block chainSetup := pathRun {} image 0x1170 16 0x1164 gp
shrincs_block chainRequest := pathRun {} image 0 16 0x1170 gp
shrincs_block chainReduce := pathRun {} image 0x11bc 16 0x1190 response
shrincs_block chainTest := symRunAux {} (compactCode.drop 111) 0x11bc 1 SymState.init
shrincs_block save := pathRun {} image 0x11e4 12 0x11c0 gp

private theorem pack_return (pc : Word) (h : pc.toNat % 4 = 0) :
    pc &&& ~~~1#64 = pc := by
  simpa using bv_add_align4 pc h 0

private theorem ret_step (s : MachineState) (pc : s.pc = 0x124c) :
    Steps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf := fetch_at_word (image := image) (idx := 147) rfl s pc (by decide)
  refine Steps.step hf ?_ (Steps.refl _)
  change ordinaryStep s (.base (.JALR .x0 .x1 0#12)) = _
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg,
    show signExtend12 0#12 = 0#64 by decide]

private abbrev scratch : List (Nat × Nat) :=
  [(0x3000,0x3008),(0x3010,0x3020),(0x3200,0x3220),(0x3400,0x3440),(0x400,0x408),(0x410,0x570),
   (0x3600,0x3608),(0x3610,0x3630),(0x31f0,0x31f8),(0,8)]
private abbrev chainScratch : List (Nat × Nat) :=
  [(0x3000,0x3008),(0x3010,0x3020),(0x3200,0x3220)]
private abbrev prfScratch : List (Nat × Nat) := [(0,8),(0x3200,0x3220),(0x3400,0x3440)]

private theorem MemEqOutside.grow {s t : MachineState} {small big : List (Nat × Nat)}
    (h : MemEqOutside small s t) (sub : ∀ e ∈ small, e ∈ big) : MemEqOutside big s t :=
  fun addr hc => h addr (fun e he => hc e (sub e he))

private theorem staticFrame (r : Result) (s : MachineState) (ranges : List (Nat × Nat))
    (h : r.st.mem.all (fun kv => kv.1.base.isNone &&
      ranges.any (fun e => decide (e.1 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < e.2))) = true) :
    MemEqOutside ranges s (r.toState s) := by
  apply SymState.memEqOutside s
  intro kv hk a ha neq
  have hb := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h kv hk)
  have hn : kv.1.base = none := by simpa using hb.1
  obtain ⟨e, he, hpos⟩ := List.any_eq_true.mp hb.2
  have hrange := of_decide_eq_true hpos
  have hout := ha e he
  rw [neq] at hout
  simp only [Addr.eval, hn] at hout
  omega

private theorem hashFrame (s : MachineState) (ans : BitVec 256) (addr : Nat)
    (hd : s.getReg .x12 = BitVec.ofNat 64 addr) (fit : addr + 32 < 2 ^ 64) :
    MemEqOutside [(addr, addr + 32)] s (writeHash s ans) := by
  apply writeHash_memEqOutside
  intro k hk a ha neq
  have ho := ha (addr, addr + 32) (by simp)
  have kn : k.toNat ≤ 24 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> decide
  rw [neq, hd, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : addr < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)] at ho
  omega

-- These request words stay zero throughout the tree traversal. The pad packet's
-- first four payload words share the HASH output buffer and are filled by its PRF.
private def zeros : List Word :=
  [0x3008,0x3020,0x3028,0x3030,0x3038,0x408,0x570,0x578,0x3608,0x3630,0x3638,0x31f8,8,32,40,48,56] ++
    (List.range 42).map (fun i => BitVec.ofNat 64 (0x3220 + 8*i))

-- The chain packet base supplies the layer bits. The response address also
-- carries the Merkle kind bit, so the merge can use it in the request header.
private theorem scratchHigh : ∀ e ∈ scratch, e.2 ≤ 0x4000 := by decide

private structure Env (s : MachineState) (seed : BitVec 128) : Prop where
  gp : s.getReg .x3 = 0x3000#64
  service : s.getReg .x5 = 0#64
  response : s.getReg .x12 = 0x3200#64
  requestLen : s.getReg .x11 = 64#64
  seed0 : s.getMem 16 = seed.extractLsb' 0 64
  seed1 : s.getMem 24 = seed.extractLsb' 64 64
  clean : ∀ a ∈ zeros, s.getMem a = 0#64
  stk0 : ∀ a : Word, 0x4000 ≤ a.toNat → (a.toNat % 64 = 8 ∨ a.toNat % 64 = 48 ∨ a.toNat % 64 = 56) →
    s.getMem a = 0#64

private theorem outsideZeros (a : Word) (ha : a ∈ zeros) :
    ∀ e ∈ scratch, a.toNat < e.1 ∨ e.2 ≤ a.toNat := by
  simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with h | ⟨i, hi, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro e he
    rw [bv_ofNat_toNat_small (by omega)]
    simp only [scratch, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

private theorem Env.keep {s t : MachineState} {seed : BitVec 128} (env : Env s seed)
    (g : t.getReg .x3 = s.getReg .x3)
    (svc : t.getReg .x5 = s.getReg .x5)
    (dst : t.getReg .x12 = 0x3200#64) (len : t.getReg .x11 = 64#64) (m : MemEqOutside scratch s t) : Env t seed :=
  ⟨g.trans env.gp, svc.trans env.service, dst, len,
    (m 16 (by decide)).trans env.seed0, (m 24 (by decide)).trans env.seed1,
    fun a ha => (m a (outsideZeros a ha)).trans (env.clean a ha),
    fun a h1 h2 => (m a (fun e he => Or.inr ((scratchHigh e he).trans h1))).trans (env.stk0 a h1 h2)⟩

private theorem zerosLow (a : Word) (ha : a ∈ zeros) : a.toNat < 0x4000 := by
  simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with ha | ⟨i, hi, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [bv_ofNat_toNat_small (by omega)]; omega

-- Memory agrees except inside the scratch ranges and at stack words whose
-- frame offset is not 8, 48 or 56.
private def FrameEq (s t : MachineState) : Prop :=
  ∀ a : Word, (∀ e ∈ scratch, a.toNat < e.1 ∨ e.2 ≤ a.toNat) →
    (a.toNat < 0x4000 ∨ a.toNat % 64 = 8 ∨ a.toNat % 64 = 48 ∨ a.toNat % 64 = 56) → t.getMem a = s.getMem a

private theorem FrameEq.trans_mem {s t u : MachineState} (f : FrameEq s t) (m : MemEqOutside scratch t u) :
    FrameEq s u := fun a ho hd => (m a ho).trans (f a ho hd)

private theorem Env.keepF {s t : MachineState} {seed : BitVec 128} (env : Env s seed)
    (g : t.getReg .x3 = s.getReg .x3)
    (svc : t.getReg .x5 = s.getReg .x5)
    (dst : t.getReg .x12 = 0x3200#64) (len : t.getReg .x11 = 64#64) (m : FrameEq s t) : Env t seed :=
  ⟨g.trans env.gp, svc.trans env.service, dst, len,
    (m 16 (by decide) (Or.inl (by decide))).trans env.seed0, (m 24 (by decide) (Or.inl (by decide))).trans env.seed1,
    fun a ha => (m a (outsideZeros a ha) (Or.inl (zerosLow a ha))).trans (env.clean a ha),
    fun a h1 h2 => (m a (fun e he => Or.inr ((scratchHigh e he).trans h1)) (Or.inr h2)).trans (env.stk0 a h1 h2)⟩

private theorem gp_entry {s : MachineState} {seed : BitVec 128} {pc : Word}
    (env : Env s seed) (hp : s.pc = pc) : gp.toState s pc = s :=
  pin_entry (entry s hp) env.gp

private theorem wordUlt {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  change decide ((BitVec.ofNat 64 a).toNat < (BitVec.ofNat 64 b).toNat) = _
  rw [bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb]

private theorem ofNat64_ne {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000)
    (ne : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb] at h
  exact ne h

private theorem wordShl (n k : Nat) :
    BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

private abbrev leafHdr (leaf : Nat) : Word := (BitVec.ofNat 64 0x3000) ||| (BitVec.ofNat 64 leaf <<< 16)

private theorem prfHdr0 (leaf : Nat) (hl : leaf < 512) :
    leafHdr leaf ||| 1#64 = packHdr0 TAG_PRF 0 3 leaf 0 0 0 := by
  rw [BitVec.or_comm _ (1#64 : Word)]
  simpa only [leafHdr, BitVec.or_assoc, show (3#64 <<< 12 : Word) = 0x3000#64 by decide,
    show (0#64 <<< 28 : Word) = 0#64 by decide, BitVec.or_zero] using
    ShrincsGolfCandidate.M167_2832.Machine.MemPreds.packHdr0_prfHt 3 leaf 0 (by decide) (by omega) (by decide)

private theorem prfHdr1 (leaf : Nat) (hl : leaf < 512) :
    (0x10000000#64 ||| leafHdr leaf) ||| 1#64 = packHdr0 TAG_PRF 0 3 leaf 1 0 0 := by
  rw [BitVec.or_comm _ (leafHdr leaf), BitVec.or_comm _ (1#64 : Word)]
  simpa only [leafHdr, BitVec.or_assoc, show (3#64 <<< 12 : Word) = 0x3000#64 by decide,
    show (1#64 <<< 28 : Word) = 0x10000000#64 by decide] using
    ShrincsGolfCandidate.M167_2832.Machine.MemPreds.packHdr0_prfHt 3 leaf 1 (by decide) (by omega) (by decide)

private theorem chainHdr (leaf ci : Nat) (hl : leaf < 512) (hc : ci < 22) :
    (BitVec.ofNat 64 ci <<< 28) ||| leafHdr leaf =
      packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0 := by
  rw [BitVec.or_comm _ (leafHdr leaf)]
  unfold leafHdr
  rw [bv_or_shift_eq_add (by decide) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  simp [packHdr0, TAG_CIRCUIT, KIND_F_HT, Nat.mod_eq_of_lt (by omega : leaf < 4096),
    Nat.mod_eq_of_lt (by omega : ci < 32)]

private theorem mergeHdr (idx h : Nat) (hi : idx < 512) (hh : h < 9) :
    (((BitVec.ofNat 64 idx <<< 16) ||| 0x3200#64) ||| (BitVec.ofNat 64 h <<< 28)) =
      packHdr0 TAG_CIRCUIT KIND_H_HT 3 idx h 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 idx <<< 16)]
  change (BitVec.ofNat 64 0x3200 ||| (BitVec.ofNat 64 idx <<< 16)) |||
    (BitVec.ofNat 64 h <<< 28) = _
  rw [bv_or_shift_eq_add (by decide) (by decide) (by omega),
    bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  simp [packHdr0, TAG_CIRCUIT, KIND_H_HT, Nat.mod_eq_of_lt (by omega : idx < 4096),
    Nat.mod_eq_of_lt (by omega : h < 32)]

private theorem merkle_hi_zero (e : Nat) (a : BitVec 256) : nodeHiBit (merkleNodeOf e a) = 0 := merkle_hiBit_zero (inMerkle_merkleNodeOf e a)

private def ResponseAt (s : MachineState) (a : BitVec 256) : Prop :=
  s.getMem 0x3200 = a.extractLsb' 0 64 ∧
  s.getMem 0x3208 = a.extractLsb' 64 64 ∧
  s.getMem 0x3210 = a.extractLsb' 128 64 ∧
  s.getMem 0x3218 = a.extractLsb' 192 64

private theorem packTopByte (x y : Word) :
    replaceByte x 7 (y.truncate 8) = ((x <<< 8) >>> 8) ||| (y <<< 56) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [replaceByte, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth]


private theorem houtFromHash (s : MachineState) (ans : BitVec 256) (hd : s.getReg .x12 = 0x3200#64) :
    ResponseAt (writeHash s ans) ans := by
  have h := writeHash_getMem_words s ans
  rw [hd] at h
  exact h

private structure LeafFixed (s : MachineState) (seed : BitVec 128) (leaf : Nat) (sp ret : Word) : Prop where
  env : Env s seed
  stack : s.getReg .x2 = sp
  height : s.getReg .x18 = 0#64
  index : s.getReg .x19 = BitVec.ofNat 64 leaf
  ret : s.getReg .x1 = ret
  header : s.getReg .x24 = leafHdr leaf
  a6 : s.getReg .x16 <<< 40 = 0#64

private theorem LeafFixed.keepA {s t : MachineState} {seed : BitVec 128} {leaf : Nat} {sp ret : Word}
    (h : LeafFixed s seed leaf sp ret)
    (regs : RegsPreserved [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,
      .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31] s t)
    (mem : MemEqOutside scratch s t) (a6 : t.getReg .x16 <<< 40 = 0#64) : LeafFixed t seed leaf sp ret :=
  ⟨h.env.keep (regs _ (by decide)) (regs _ (by decide))
    ((regs _ (by decide)).trans h.env.response) ((regs _ (by decide)).trans h.env.requestLen) mem,
    (regs _ (by decide)).trans h.stack, (regs _ (by decide)).trans h.height,
    (regs _ (by decide)).trans h.index, (regs _ (by decide)).trans h.ret,
    (regs _ (by decide)).trans h.header, a6⟩

private theorem LeafFixed.keep {s t : MachineState} {seed : BitVec 128} {leaf : Nat} {sp ret : Word}
    (h : LeafFixed s seed leaf sp ret)
    (regs : RegsPreserved [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x17,
      .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31] s t)
    (mem : MemEqOutside scratch s t) : LeafFixed t seed leaf sp ret :=
  h.keepA (fun r hr => regs r (fun hm => hr (by revert hm; cases r <;> decide))) mem
    (by rw [regs .x16 (by decide)]; exact h.a6)

private theorem shl_shl40_zero (x : Word) (n : Nat) (hn : 24 ≤ n) : (x <<< n) <<< 40 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases h1 : i < 40
  · simp [h1]
  · have h2 : i - 40 < n := by omega
    simp [h1, h2]

private abbrev payload (s : MachineState) (i : Nat) : Word × Word :=
  (s.getMem (BitVec.ofNat 64 (0x410+16*i)), s.getMem (BitVec.ofNat 64 (0x418+16*i)))

private abbrev nodeWords (a : Node) : Word × Word := (nodeLo0 a, nodeLo1 a)

-- Accumulate each endpoint bit in its final header position.
private def packedLeafMask (ends : List Node) : Word :=
  (BitVec.ofNat 64 (hiMaskOf ends) <<< 40) ||| 256#64

private theorem orSwap (a b c : Word) : (a ||| b) ||| c = (a ||| c) ||| b := by
  rw [BitVec.or_assoc a b c, BitVec.or_comm b c, ← BitVec.or_assoc]

private theorem packedLeafMask_append (ends : List Node) (e : Node) (hc : ends.length < 22) :
    packedLeafMask ends ||| (BitVec.ofNat 64 (nodeHiBit e) <<< (ends.length + 40)) =
      packedLeafMask (ends ++ [e]) := by
  let c := ends.length
  have added : (BitVec.ofNat 64 (hiMaskOf ends)) ||| (BitVec.ofNat 64 (nodeHiBit e) <<< c) =
      BitVec.ofNat 64 (hiMaskOf (ends ++ [e])) := by
    rw [bv_or_shift_eq_add (ShrincsGolfCandidate.M167_2832.Machine.MemPreds.hiMaskOf_lt_pow _) (by omega) (by
      have small : nodeHiBit e < 2 := by unfold nodeHiBit; split <;> decide
      have hp : 2^c ≤ 2^22 := Nat.pow_le_pow_right (by decide) (by omega)
      have hle := Nat.mul_le_mul (Nat.le_of_lt small) hp
      change nodeHiBit e * 2^c < 2^64
      omega), ShrincsGolfCandidate.M167_2832.Machine.MemPreds.hiMaskOf_append_singleton]
  unfold packedLeafMask
  rw [BitVec.shiftLeft_add, ← added, BitVec.shiftLeft_or_distrib]
  exact orSwap _ _ _

private def packedLeafHeader (leaf : Nat) (ends : List Node) : Word :=
  packedLeafMask ends ||| leafHdr leaf

private theorem packedLeafHeader_append (leaf : Nat) (ends : List Node) (e : Node) (hc : ends.length < 22) :
    packedLeafHeader leaf ends ||| (BitVec.ofNat 64 (nodeHiBit e) <<< (ends.length + 40)) =
      packedLeafHeader leaf (ends ++ [e]) := by
  unfold packedLeafHeader
  rw [orSwap (packedLeafMask ends) (leafHdr leaf) (BitVec.ofNat 64 (nodeHiBit e) <<< (ends.length + 40)),
    packedLeafMask_append ends e hc]

private structure EndTable (s : MachineState) (leaf : Nat) (ends : List Node) : Prop where
  index : s.getReg .x22 = BitVec.ofNat 64 ends.length
  mask : s.getReg .x25 = packedLeafHeader leaf ends
  words : ∀ i < ends.length, payload s i = nodeWords (ends.getD i 0)

private theorem EndTable.keep {s t : MachineState} {leaf : Nat} {ends : List Node} (h : EndTable s leaf ends)
    (hi : ends.length ≤ 22) (idx : t.getReg .x22 = s.getReg .x22) (mask : t.getReg .x25 = s.getReg .x25)
    (mem : ∀ a : Word, 0x410 ≤ a.toNat → a.toNat < 0x570 → t.getMem a = s.getMem a) :
    EndTable t leaf ends := by
  refine ⟨idx.trans h.index, mask.trans h.mask, fun i hlt => ?_⟩
  suffices payload t i = payload s i by rw [this, h.words i hlt]
  refine Prod.ext (mem _ ?_ ?_) (mem _ ?_ ?_) <;>
    rw [bv_ofNat_toNat_small (by omega)] <;> omega

private theorem staticTable {s t : MachineState} (mem : MemEqOutside prfScratch s t)
    (a : Word) (lo : 0x410 ≤ a.toNat) (hi : a.toNat < 0x570) : t.getMem a = s.getMem a := by
  apply mem
  intro e he
  simp only [prfScratch, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> dsimp only <;> omega

private structure CoefsAt (s : MachineState) (a0 a1 a2 a3 : BitVec 128) : Prop where
  c0lo : s.getMem 0x3400 = a0.extractLsb' 0 64
  c0hi : s.getMem 0x3408 = a0.extractLsb' 64 64
  c1lo : s.getMem 0x3410 = a1.extractLsb' 0 64
  c1hi : s.getMem 0x3418 = a1.extractLsb' 64 64
  c2lo : s.getMem 0x3420 = a2.extractLsb' 0 64
  c2hi : s.getMem 0x3428 = a2.extractLsb' 64 64
  c3lo : s.getMem 0x3430 = a3.extractLsb' 0 64
  c3hi : s.getMem 0x3438 = a3.extractLsb' 64 64

private theorem CoefsAt.keep {s t : MachineState} {a0 a1 a2 a3 : BitVec 128}
    (h : CoefsAt s a0 a1 a2 a3)
    (mem : ∀ a : Word, 0x3400 ≤ a.toNat → a.toNat < 0x3440 → t.getMem a = s.getMem a) :
    CoefsAt t a0 a1 a2 a3 :=
  ⟨(mem _ (by decide) (by decide)).trans h.c0lo, (mem _ (by decide) (by decide)).trans h.c0hi,
   (mem _ (by decide) (by decide)).trans h.c1lo, (mem _ (by decide) (by decide)).trans h.c1hi,
   (mem _ (by decide) (by decide)).trans h.c2lo, (mem _ (by decide) (by decide)).trans h.c2hi,
   (mem _ (by decide) (by decide)).trans h.c3lo, (mem _ (by decide) (by decide)).trans h.c3hi⟩

private theorem packHalf (x y : Word) :
    replaceHalfword x 3 (y.truncate 16) = ((x <<< 16) >>> 16) ||| (y <<< 48) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp [replaceHalfword, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth]

-- The repeat header: kind + 8 and step 0.
private theorem repHdr (kind layer idx1 idx2 : Nat) (hk : kind < 8) :
    packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0 + 2048#64 =
      packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 0 0 := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = (layer % 16) * 2 ^ 12 + (idx1 % 4096) * 2 ^ 16 + (idx2 % 32) * 2 ^ 28 := ⟨_, rfl⟩
  have hB : B < 2 ^ 33 := by
    have h1 : layer % 16 < 16 := Nat.mod_lt _ (by decide)
    have h2 : idx1 % 4096 < 4096 := Nat.mod_lt _ (by decide)
    have h3 : idx2 % 32 < 32 := Nat.mod_lt _ (by decide)
    omega
  have hl : packHdr0 TAG_CIRCUIT kind layer idx1 idx2 0 0 = BitVec.ofNat 64 (kind * 256 + B) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [Nat.mod_eq_of_lt (show kind < 16 by omega), hBdef]
    simp only [TAG_CIRCUIT, Nat.zero_mod]; ring
  have hr : packHdr0 TAG_CIRCUIT (kind + KIND_REP) layer idx1 idx2 0 0 = BitVec.ofNat 64 ((kind + 8) * 256 + B) := by
    unfold packHdr0; apply congrArg (BitVec.ofNat 64)
    rw [Nat.mod_eq_of_lt (show kind + KIND_REP < 16 by unfold KIND_REP; omega), hBdef]
    simp only [TAG_CIRCUIT, KIND_REP, Nat.zero_mod]; ring
  rw [hl, hr]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

-- The final repeat call: read the answer, reduce word 2 and pack it into the top halfword.
private theorem repFinish (u : MachineState) (y : BitVec 256) (e : Nat) (pc : u.pc = 0x122c)
    (t5 : u.getReg .x30 = 1#64) (dst : u.getReg .x12 = 0x3200#64) (hout : ResponseAt u y)
    (div : u.getReg .x31 = BitVec.ofNat 64 (mHi e)) :
    let t := finLast.res.toState u
    let w := t.setPC (t.getReg .x1 &&& ~~~1#64)
    Steps image u 9 12 w ∧ w.getReg .x14 = nodeLo0 (merkleNodeOf e y) ∧
      w.getReg .x15 = nodeLo1 (merkleNodeOf e y) ∧
      RegsPreserved [.x6, .x14, .x15, .x30] u w ∧ MemEqOutside scratch u w := by
  dsimp only
  have prep : Steps image u 8 11 (finLast.res.toState u) :=
    path_steps finLast trivial (pin_entry (pin_entry (entry u pc) dst) t5)
  refine ⟨prep.trans (ret_step _ rfl), ?_, ?_, ?_, ?_⟩
  · change u.getMem 0x3200 = _
    exact hout.1.trans (merkleNodeOf_parts e y).1.symm
  · change replaceHalfword (u.getMem 0x3208) 3 ((rv64_remu (u.getMem 0x3210) (u.getReg .x31)).truncate 16) = _
    rw [packHalf]
    rw [show u.getMem 0x3208 = _ from hout.2.1, show u.getMem 0x3210 = _ from hout.2.2.1, div]
    exact (merkleNodeOf_parts e y).2.1.symm
  · intro r hr
    cases r <;> first | rfl | exact dst.symm | (exfalso; exact hr (by decide))
  · exact staticFrame finLast.res u scratch (by decide)

private abbrev repClob : List Reg := [.x6, .x10, .x11, .x14, .x15, .x28, .x30, .x31]

-- `e` repeat calls (`e = 1` or `e = 2`), then the Merkle reduction and the return.
set_option maxHeartbeats 400000 in
private theorem repRun {s : MachineState} {kind i1 i2 e : Nat} {x : BitVec 256}
    (pc : s.pc = 0x11fc) (he : e = 1 ∨ e = 2) (hk : kind < 8)
    (t5 : s.getReg .x30 = BitVec.ofNat 64 e)
    (hdr : s.getReg .x6 = packHdr0 TAG_CIRCUIT kind 3 i1 i2 0 0)
    (svc : s.getReg .x5 = 0#64) (dst : s.getReg .x12 = 0x3200#64)
    (hout : ResponseAt s x)
    (z1 : s.getMem 0x31f8 = 0#64) (z6 : s.getMem 0x3220 = 0#64) (z7 : s.getMem 0x3228 = 0#64) :
    Run s (Scheme.repStepsM (fun j y => wireRep kind 3 0 i1 i2 j y) e 0 x) 40 400
      (fun t y => t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf e y) ∧ t.getReg .x15 = nodeLo1 (merkleNodeOf e y) ∧
        RegsPreserved repClob s t ∧ t.getReg .x11 = 64#64 ∧ MemEqOutside scratch s t) := by
  rcases he with rfl | rfl
  · let c := fin1.res.toState s
    have lead : Steps image s 11 14 c :=
      path_steps fin1 trivial (pin_entry (pin_entry (entry s pc) dst) t5)
    have fetchC : fetch image c = some (.base .ECALL) := path_ecall fin1 (s := s) trivial rfl
    have h10 : c.getReg .x10 = 0x31f0#64 := rfl
    have h11 : c.getReg .x11 = 64#64 := rfl
    have h12 : c.getReg .x12 = 0x3200#64 := rfl
    have other (a : Word) (ne : a ≠ 0x31f0) : c.getMem a = s.getMem a := by
      change (if a = 0x31f0 then _ else _) = _
      rw [if_neg ne]; rfl
    have head : c.getMem 0x31f0 = packHdr0 TAG_CIRCUIT (kind + KIND_REP) 3 i1 i2 0 0 := by
      change s.getReg .x6 + 2048#64 = _
      rw [hdr]; exact repHdr kind 3 i1 i2 hk
    have packet : hashInput c = wireRep kind 3 0 i1 i2 0 x := by
      rw [hashInput_of_memory c 0x31f0 1 (by decide) h10 h11 (by decide) (by decide)]
      unfold wireRep
      apply mkQuery_congr
      intro j hj
      interval_cases j
      · exact head
      · exact (other 0x31f8 (by decide)).trans z1
      · exact (other 0x3200 (by decide)).trans hout.1
      · exact (other 0x3208 (by decide)).trans hout.2.1
      · exact (other 0x3210 (by decide)).trans hout.2.2.1
      · exact (other 0x3218 (by decide)).trans hout.2.2.2
      · exact (other 0x3220 (by decide)).trans z6
      · exact (other 0x3228 (by decide)).trans z7
    have valid := hashArgumentsValid_of c 0x31f0 0x3200 1 h10 h11 h12
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [Scheme.repStepsM]
    refine (Run.pre lead ((Run.hash fetchC svc valid packet).bind (k' := 9) (c' := 12)
      fun u y eq => ?_)).weaken (by decide) (by change 14 + (130 * 1 + 12) ≤ 400; decide) (fun _ _ hp => hp)
    subst u
    obtain ⟨fsteps, f14, f15, fregs, fmem⟩ := repFinish (writeHash c y) y 1
      (by rw [writeHash_pc]; rfl) rfl rfl (houtFromHash c y rfl) (by first | rfl | decide)
    refine (Run.done y fsteps).weaken le_rfl le_rfl ?_
    rintro _ y ⟨rfl, rfl⟩
    refine ⟨rfl, f14, f15, ?_, rfl, ?_⟩
    · intro r hr
      cases r <;> first | rfl | exact dst.symm | (exfalso; exact hr (by decide))
    · exact (staticFrame fin1.res s scratch (by decide)).trans
        ((MemEqOutside.grow (hashFrame c y 0x3200 rfl (by decide)) (big := scratch) (by decide)).trans fmem)
  · let c := fin2.res.toState s
    have lead : Steps image s 11 14 c :=
      path_steps fin2 trivial (pin_entry (pin_entry (entry s pc) dst) t5)
    have fetchC : fetch image c = some (.base .ECALL) := path_ecall fin2 (s := s) trivial rfl
    have h10 : c.getReg .x10 = 0x31f0#64 := rfl
    have h11 : c.getReg .x11 = 64#64 := rfl
    have h12 : c.getReg .x12 = 0x3200#64 := rfl
    have other (a : Word) (ne : a ≠ 0x31f0) : c.getMem a = s.getMem a := by
      change (if a = 0x31f0 then _ else _) = _
      rw [if_neg ne]; rfl
    have head : c.getMem 0x31f0 = packHdr0 TAG_CIRCUIT (kind + KIND_REP) 3 i1 i2 0 0 := by
      change s.getReg .x6 + 2048#64 = _
      rw [hdr]; exact repHdr kind 3 i1 i2 hk
    have packet : hashInput c = wireRep kind 3 0 i1 i2 0 x := by
      rw [hashInput_of_memory c 0x31f0 1 (by decide) h10 h11 (by decide) (by decide)]
      unfold wireRep
      apply mkQuery_congr
      intro j hj
      interval_cases j
      · exact head
      · exact (other 0x31f8 (by decide)).trans z1
      · exact (other 0x3200 (by decide)).trans hout.1
      · exact (other 0x3208 (by decide)).trans hout.2.1
      · exact (other 0x3210 (by decide)).trans hout.2.2.1
      · exact (other 0x3218 (by decide)).trans hout.2.2.2
      · exact (other 0x3220 (by decide)).trans z6
      · exact (other 0x3228 (by decide)).trans z7
    have valid := hashArgumentsValid_of c 0x31f0 0x3200 1 h10 h11 h12
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [Scheme.repStepsM]
    refine (Run.pre lead ((Run.hash fetchC svc valid packet).bind (k' := 14) (c' := 146)
      fun u y eq => ?_)).weaken (by decide) (by change 14 + (130 * 1 + 146) ≤ 400; decide) (fun _ _ hp => hp)
    subst u
    let u1 := writeHash c y
    let c2 := finNext.res.toState u1
    have lead2 : Steps image u1 4 4 c2 :=
      path_steps finNext trivial (pin_entry (pin_entry (entry u1 (by rw [writeHash_pc]; rfl)) rfl) rfl)
    have fetch2 : fetch image c2 = some (.base .ECALL) := path_ecall finNext (s := u1) trivial rfl
    have hu1 : MemEqOutside [(0x3200, 0x3200 + 32)] c u1 := hashFrame c y 0x3200 rfl (by decide)
    have other2 (a : Word) (ne : a ≠ 0x31f0) : c2.getMem a = u1.getMem a := by
      change (if a = 0x31f0 then _ else _) = _
      rw [if_neg ne]; rfl
    have hy : ResponseAt u1 y := houtFromHash c y rfl
    have head2 : c2.getMem 0x31f0 = packHdr0 TAG_CIRCUIT (kind + KIND_REP) 3 i1 i2 1 0 := by
      first
        | (change (s.getReg .x6 + 2048#64) + 0x200000000#64 = _
           rw [hdr, repHdr kind 3 i1 i2 hk]; exact Machine.RepSpecs.packHdr0_rep_step1 kind 3 i1 i2)
        | (change (s.getReg .x6 + 2048#64) + (1#64 <<< 33) = _
           rw [hdr, repHdr kind 3 i1 i2 hk]; exact Machine.RepSpecs.packHdr0_rep_step1 kind 3 i1 i2)
    have far (a : Word) (ha : a.toNat < 0x3200 ∨ 0x3220 ≤ a.toNat) (ne : a ≠ 0x31f0) :
        c2.getMem a = s.getMem a :=
      (other2 a ne).trans ((hu1 a (by intro e he; simp at he; subst he; omega)).trans (other a ne))
    have packet2 : hashInput c2 = wireRep kind 3 0 i1 i2 1 y := by
      rw [hashInput_of_memory c2 0x31f0 1 (by decide) rfl rfl (by decide) (by decide)]
      unfold wireRep
      apply mkQuery_congr
      intro j hj
      interval_cases j
      · exact head2
      · exact (far 0x31f8 (by decide) (by decide)).trans z1
      · exact (other2 0x3200 (by decide)).trans hy.1
      · exact (other2 0x3208 (by decide)).trans hy.2.1
      · exact (other2 0x3210 (by decide)).trans hy.2.2.1
      · exact (other2 0x3218 (by decide)).trans hy.2.2.2
      · exact (far 0x3220 (by decide) (by decide)).trans z6
      · exact (far 0x3228 (by decide) (by decide)).trans z7
    have valid2 := hashArgumentsValid_of c2 0x31f0 0x3200 1 rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
    refine (Run.pre lead2 ((Run.hash fetch2 svc valid2 packet2).bind (k' := 9) (c' := 12)
      fun u y2 eq => ?_)).weaken (by decide) (by change 4 + (130 * 1 + 12) ≤ 146; decide) (fun _ _ hp => hp)
    subst u
    obtain ⟨fsteps, f14, f15, fregs, fmem⟩ := repFinish (writeHash c2 y2) y2 2
      (by rw [writeHash_pc]; rfl) (by first | rfl | decide) rfl (houtFromHash c2 y2 rfl)
      (by first | rfl | decide)
    refine (Run.done y2 fsteps).weaken le_rfl le_rfl ?_
    rintro _ y2 ⟨rfl, rfl⟩
    refine ⟨rfl, f14, f15, ?_, rfl, ?_⟩
    · intro r hr
      cases r <;> first | rfl | exact dst.symm | (exfalso; exact hr (by decide))
    · exact (staticFrame fin2.res s scratch (by decide)).trans
        ((MemEqOutside.grow hu1 (big := scratch) (by decide)).trans
          ((staticFrame finNext.res u1 scratch (by decide)).trans
            ((MemEqOutside.grow (hashFrame c2 y2 0x3200 rfl (by decide)) (big := scratch) (by decide)).trans fmem)))

private def Prf0Call (s : MachineState) : MachineState := prf0.res.toState s

private theorem Prf0Prefix_steps {s : MachineState} {seed leaf sp ret}
    (fixedRegs : LeafFixed s seed leaf sp ret)
    (pc : s.pc = 0x10d0) (hl : leaf < 512) :
    let call := Prf0Call s
    Steps image s 4 4 call ∧ fetch image call = some (.base .ECALL) ∧
    call.getReg .x5 = 0#64 ∧ hashArgumentsValid call = true ∧
    hashInput call = wirePrfHt 3 0 leaf 0 seed ∧
    call.getReg .x12 = 0x3400#64 ∧ call.getReg .x10 = 0#64 ∧ MemEqOutside [(0,8)] s call ∧
    call.getReg .x13 = s.getReg .x24 ||| 1#64 := by
  dsimp only
  let call := Prf0Call s
  have pre : Steps image s 4 4 call :=
    path_steps prf0 trivial (gp_entry fixedRegs.env pc)
  have frame := staticFrame prf0.res s [(0,8)] (by decide)
  have dest : call.getReg .x12 = 0x3400#64 := by first | rfl | decide
  have len : call.getReg .x11 = 64#64 := fixedRegs.env.requestLen
  have packet : hashInput call = wirePrfHt 3 0 leaf 0 seed := by
    rw [hashInput_of_memory call 0 1 (by decide) rfl len (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr
    intro j hj
    have hh : call.getMem 0 = packHdr0 TAG_PRF 0 3 leaf 0 0 0 := by
      change s.getReg .x24 ||| 1#64 = _
      rw [fixedRegs.header]
      exact prfHdr0 leaf hl
    have zeroWord (j : Word) (hj : j ∈ zeros) (ne : j ≠ 0) : call.getMem j = 0#64 := by
      change (if j = 0 then _ else _) = _
      rw [if_neg ne]
      exact fixedRegs.env.clean j hj
    interval_cases j
    · exact hh
    · exact zeroWord _ (by decide) (by decide)
    · exact fixedRegs.env.seed0
    · exact fixedRegs.env.seed1
    · exact zeroWord _ (by decide) (by decide)
    · exact zeroWord _ (by decide) (by decide)
    · exact zeroWord _ (by decide) (by decide)
    · exact zeroWord _ (by decide) (by decide)
  have valid : hashArgumentsValid call = true :=
    hashArgumentsValid_of call 0 0x3400 1 rfl len dest (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨pre, path_ecall prf0 trivial rfl, fixedRegs.env.service, valid, packet, dest, rfl, frame, rfl⟩

private theorem prfPair {s : MachineState} {seed leaf sp ret}
    (lk : LeafFixed s seed leaf sp ret) (tab : EndTable s leaf [])
    (pc : s.pc = 0x10d0) (hl : leaf < 512) :
    Run s (do let p0 ← hQuery (wirePrfHt 3 0 leaf 0 seed)
              let p1 ← hQuery (wirePrfHt 3 0 leaf 1 seed)
              pure (p0, p1)) 16 274
      (fun t pr =>
        t.pc = 0x10fc ∧ LeafFixed t seed leaf sp ret ∧ EndTable t leaf [] ∧
        CoefsAt t (pr.1.extractLsb' 0 128) (pr.1.extractLsb' 128 128)
          (pr.2.extractLsb' 0 128) (pr.2.extractLsb' 128 128) ∧
        MemEqOutside scratch s t) := by
  obtain ⟨lead0, fetch0, svc0, valid0, pkt0, dst0, a0_0, frame0, a3_0⟩ :=
    Prf0Prefix_steps lk pc hl
  let call0 := Prf0Call s
  refine (Run.pre lead0 ((Run.hash fetch0 svc0 valid0 pkt0).bind (k' := 6) (c' := 135)
      fun u0 p0 eq0 => ?_)).weaken (by decide) (by change 4 + (130 * 1 + 135) ≤ 274; decide) (fun _ _ h => h)
  subst u0
  let u0 := writeHash call0 p0
  have u0pc : u0.pc = 0x10e4 := by rw [writeHash_pc]; rfl
  let call1 := prf1Req.res.toState u0
  have lead1 : Steps image u0 4 4 call1 :=
    path_steps prf1Req trivial (pin_entry (pin_entry (entry u0 u0pc) rfl) dst0)
  have fetch1 : fetch image call1 = some (.base .ECALL) := path_ecall prf1Req trivial rfl
  have svc1 : call1.getReg .x5 = 0#64 := lk.env.service
  have len1 : call1.getReg .x11 = 64#64 := lk.env.requestLen
  have dst1 : call1.getReg .x12 = 0x3420#64 := rfl
  have a0_1 : call1.getReg .x10 = 0#64 := a0_0
  have frame01 : MemEqOutside [(0, 8), (0x3400, 0x3420)] s call1 := by
    have f0 := MemEqOutside.grow frame0 (big := [(0, 8), (0x3400, 0x3420)]) (by decide)
    have fH0 := MemEqOutside.grow (hashFrame call0 p0 0x3400 dst0 (by decide))
      (big := [(0, 8), (0x3400, 0x3420)]) (by decide)
    have f1 := MemEqOutside.grow (staticFrame prf1Req.res u0 [(0, 8)] (by decide))
      (big := [(0, 8), (0x3400, 0x3420)]) (by decide)
    exact (f0.trans fH0).trans f1
  have pkt1 : hashInput call1 = wirePrfHt 3 0 leaf 1 seed := by
    rw [hashInput_of_memory call1 0 1 (by decide) a0_1 len1 (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr
    intro j hj
    have hh : call1.getMem 0 = packHdr0 TAG_PRF 0 3 leaf 1 0 0 := by
      change 0x10000000#64 ||| (s.getReg .x24 ||| 1#64) = _
      rw [lk.header, ← BitVec.or_assoc]
      exact prfHdr1 leaf hl
    have zeroWord (j : Word) (hj : j ∈ zeros) (hne : ∀ e ∈ ([(0, 8), (0x3400, 0x3420)] : List (Nat × Nat)),
        j.toNat < e.1 ∨ e.2 ≤ j.toNat) : call1.getMem j = 0#64 :=
      (frame01 j hne).trans (lk.env.clean j hj)
    interval_cases j
    · exact hh
    · exact zeroWord _ (by decide) (by decide)
    · exact (frame01 16 (by decide)).trans lk.env.seed0
    · exact (frame01 24 (by decide)).trans lk.env.seed1
    · exact zeroWord _ (by decide) (by decide)
    · exact zeroWord _ (by decide) (by decide)
    · exact zeroWord _ (by decide) (by decide)
    · exact zeroWord _ (by decide) (by decide)
  have valid1 := hashArgumentsValid_of call1 0 0x3420 1 a0_1 len1 dst1
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine (Run.pre lead1 ((Run.hash fetch1 svc1 valid1 pkt1).bind (k' := 1) (c' := 1)
      fun u1 p1 eq1 => ?_)).weaken (by decide) (by change 4 + (130 * 1 + 1) ≤ 135; decide) (fun _ _ h => h)
  subst u1
  let u1 := writeHash call1 p1
  let t := prf1Done.res.toState u1
  have stepDone : Steps image u1 1 1 t := path_steps prf1Done trivial (pin_entry (entry u1 (by rw [writeHash_pc]; rfl)) rfl)
  have hmemPrf : MemEqOutside prfScratch s t := fun a ha => by
    have h0 := ha (0, 8) (by decide)
    have h34 := ha (0x3400, 0x3440) (by decide)
    have fA := frame01 a (by intro e he; simp at he; rcases he with rfl | rfl <;> omega)
    have fH1 := hashFrame call1 p1 0x3420 dst1 (by decide) a (by intro e he; simp at he; subst he; omega)
    exact fH1.trans fA
  have mem : MemEqOutside scratch s t := MemEqOutside.grow hmemPrf (big := scratch) (by decide)
  let changes : List Reg := [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x17,
    .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31]
  have reg : RegsPreserved changes s t := by
    intro r hr
    cases r <;> first | rfl | exact lk.env.gp.symm | exact lk.env.response.symm | (exfalso; exact hr (by decide))
  have hw0 := writeHash_getMem_words call0 p0
  rw [dst0] at hw0
  have hw1 := writeHash_getMem_words call1 p1
  rw [dst1] at hw1
  have keepP0 (a : Word) (ha1 : 0x3400 ≤ a.toNat) (ha2 : a.toNat < 0x3420) : t.getMem a = u0.getMem a := by
    have f1 := staticFrame prf1Req.res u0 [(0, 8)] (by decide) a (by intro e he; simp at he; subst he; omega)
    have fH1 := hashFrame call1 p1 0x3420 dst1 (by decide) a (by intro e he; simp at he; subst he; omega)
    exact fH1.trans f1
  have hcoefs : CoefsAt t (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
      (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) := by
    refine ⟨(keepP0 _ (by decide) (by decide)).trans (hw0.1.trans ?_),
      (keepP0 _ (by decide) (by decide)).trans (hw0.2.1.trans ?_),
      (keepP0 _ (by decide) (by decide)).trans (hw0.2.2.1.trans ?_),
      (keepP0 _ (by decide) (by decide)).trans (hw0.2.2.2.trans ?_),
      hw1.1.trans ?_, hw1.2.1.trans ?_, hw1.2.2.1.trans ?_, hw1.2.2.2.trans ?_⟩ <;>
      (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb', hi,
        show i < 128 by omega, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega])
  refine (Run.done (p0, p1) stepDone).weaken le_rfl le_rfl ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨rfl, lk.keep reg mem, tab.keep (by decide) rfl rfl (staticTable hmemPrf), hcoefs, mem⟩

private theorem slot_addr (base c : Nat) :
    (BitVec.ofNat 64 c <<< 4) + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 16*c) := by
  rw [wordShl, bv_ofNat_add]
  congr 1
  omega

private theorem slot_ne (base j c : Nat) (hj : j < 22) (hc : c < 22) (hb : base ≤ 0x418)
    (diff : j ≠ c) :
    (BitVec.ofNat 64 (base + 16*j) : Word) ≠ BitVec.ofNat 64 (base+16*c) :=
  ofNat64_ne (by omega) (by omega) (by omega)

private theorem seed_hi (w : BitVec 128) : nodeHiBit (seedNode w) = 0 := by
  exact nodeHiBit_seedNode w

private theorem table_append {s t : MachineState} {leaf : Nat} {ends : List Node} (e : Node)
    (ht : EndTable s leaf ends) (hc : ends.length < 22)
    (idx : t.getReg .x22 = BitVec.ofNat 64 (ends.length + 1))
    (mask : t.getReg .x25 = packedLeafHeader leaf (ends ++ [e]))
    (mem : ∀ a : Word, t.getMem a =
      if a = BitVec.ofNat 64 (0x418 + 16*ends.length) then nodeLo1 e
      else if a = BitVec.ofNat 64 (0x410+16*ends.length) then nodeLo0 e else s.getMem a) :
    EndTable t leaf (ends ++ [e]) := by
  refine ⟨by simpa using idx, mask, ?_⟩
  intro j hj
  have bound : j ≤ ends.length := by simp only [List.length_append, List.length_singleton] at hj; omega
  by_cases same : j = ends.length
  · subst j
    have ne : (BitVec.ofNat 64 (0x410 + 16*ends.length) : Word) ≠
        BitVec.ofNat 64 (0x418+16*ends.length) := ofNat64_ne (by omega) (by omega) (by omega)
    have hd : (ends ++ [e]).getD ends.length 0 = e := by
      simp [List.getD, List.getElem?_append]
    change (t.getMem _, t.getMem _) = nodeWords _
    rw [mem, mem, if_neg ne, if_pos rfl, if_pos rfl, hd]
  · have hjlt : j < ends.length := by omega
    have hd : (ends ++ [e]).getD j 0 = ends.getD j 0 := by
      simp [List.getD, List.getElem?_append, hjlt]
    rw [hd, ← ht.words j hjlt]
    apply Prod.ext
    · change t.getMem _ = s.getMem _
      rw [mem, if_neg (ofNat64_ne (by omega) (by omega) (by omega)),
        if_neg (slot_ne _ _ _ (by omega) hc (by decide) same)]
    · change t.getMem _ = s.getMem _
      rw [mem, if_neg (slot_ne _ _ _ (by omega) hc (by decide) same),
        if_neg (ofNat64_ne (by omega) (by omega) (by omega))]

private def chainClob : List Reg :=
  [.x6,.x7,.x10,.x13,.x14,.x15,.x16,.x28,.x29,.x30,.x31]

-- Round zero uses divisor 143. All later rounds use 135.
private structure ChainReady (s : MachineState) (seed : BitVec 128)
    (leaf ci k : Nat) (nd : Node) (ret : Word) : Prop where
  env : Env s seed
  source : s.getReg .x10 = 0x3000#64
  lo : s.getReg .x14 = nodeLo0 nd
  hi : s.getReg .x15 = nodeLo1 nd
  bitHdr : s.getReg .x16 <<< 40 = BitVec.ofNat 64 (nodeHiBit nd) <<< 40
  bit : k ≠ 0 → s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)
  hdr : s.getReg .x29 = packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0
  step : s.getReg .x28 = BitVec.ofNat 64 k
  limit : s.getReg .x30 = 42#64
  divisor : s.getReg .x31 = if k = 0 then 143#64 else 135#64

private theorem fixedChainStep {s : MachineState} {seed leaf ci k nd ret}
    (pc : s.pc = 0x1170) (ok : ChainReady s seed leaf ci k nd ret)
    (hl : leaf < 422) (hc : ci < 22) (hk : k < 42) :
    Run s (hQuery (wireCircuit 1 (by decide) KIND_F_HT 3 0 leaf ci k [nd])) 20 152
      (fun t a => t.pc = (if k+1 = 42 then 0x11c0 else 0x1170) ∧
        ChainReady t seed leaf ci (k+1) (rcRed 1 k a) ret ∧
        RegsPreserved chainClob s t ∧ MemEqOutside chainScratch s t) := by
  let call := chainRequest.res.toState s
  have pre : Steps image s 7 7 call := path_steps chainRequest trivial (gp_entry ok.env pc)
  have fetchCall := path_ecall chainRequest (s := s) trivial rfl
  have h10 : call.getReg .x10 = 0x3000#64 := ok.source
  have h11 : call.getReg .x11 = 64#64 := ok.env.requestLen
  have h12 : call.getReg .x12 = 0x3200#64 := ok.env.response
  have service : call.getReg .x5 = 0#64 := ok.env.service
  have valid := hashArgumentsValid_of call 0x3000 0x3200 1 h10 h11 h12
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have before := staticFrame chainRequest.res s chainScratch (by decide)
  have packet : hashInput call = wireCircuit 1 (by decide) KIND_F_HT 3 0 leaf ci k [nd] := by
    rw [hashInput_of_memory call 0x3000 1 (by decide) h10 h11 (by decide) (by decide)]
    unfold wireCircuit
    apply mkQuery_congr
    intro j hj
    interval_cases j
    · change ((s.getReg .x28 <<< 33) ||| s.getReg .x29) ||| (s.getReg .x16 <<< 40) = _
      rw [ok.step, ok.hdr, ok.bitHdr, BitVec.or_comm _ (packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0)]
      exact packHdr0_step_hi_or KIND_F_HT 3 leaf ci k nd (by decide) (by decide)
        (by omega) (by omega) (by omega)
    · exact (before 0x3008 (by decide)).trans (ok.env.clean 0x3008 (by decide))
    · exact ok.lo
    · exact ok.hi
    · exact (before 0x3020 (by decide)).trans (ok.env.clean 0x3020 (by decide))
    · exact (before 0x3028 (by decide)).trans (ok.env.clean 0x3028 (by decide))
    · exact (before 0x3030 (by decide)).trans (ok.env.clean 0x3030 (by decide))
    · exact (before 0x3038 (by decide)).trans (ok.env.clean 0x3038 (by decide))
  rw [← bind_pure (hQuery (wireCircuit 1 (by decide) KIND_F_HT 3 0 leaf ci k [nd]))]
  refine Run.pre pre (((Run.hash fetchCall service valid packet).bind (k' := 12) (c' := 15)) ?_)
  intro u a he
  subst u
  let u := writeHash call a
  let v := chainReduce.res.toState u
  let t := chainTest.res.toState v
  have dec : Steps image u 11 14 v := path_steps chainReduce trivial (pin_entry (entry _ rfl) h12)
  have br : Steps image v 1 1 t :=
    block_steps chainTest (atPC _ 111 rfl (by decide)) trivial (entry v rfl)
  have ct : v.getReg .x28 = BitVec.ofNat 64 (k+1) := by
    change s.getReg .x28 + 1#64 = _
    rw [ok.step, bv_ofNat_add]
  have nextPC : t.pc = (if k+1 = 42 then 0x11c0 else 0x1170) := by
    change (if (v.getReg .x28 != v.getReg .x30) then 0x1170 else 0x11c0) = _
    rw [ct, show v.getReg .x30 = 42#64 from ok.limit]
    by_cases h : k+1 = 42
    · simp [h]
    · have ne := ofNat64_ne (by omega : k+1 < 0x10000000) (by decide : 42 < 0x10000000) h
      simp only [if_neg h, bne_iff_ne.mpr ne, if_true]
  have hw := writeHash_getMem_words call a
  rw [h12] at hw
  have first : k < 1 ↔ k = 0 := by omega
  have value : t.getReg .x14 = nodeLo0 (rcRed 1 k a) ∧
      t.getReg .x15 = nodeLo1 (rcRed 1 k a) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (rcRed 1 k a)) := by
    change u.getMem 0x3200 = _ ∧
      (((u.getMem 0x3208 <<< 7) >>> 7) ||| (rv64_remu (u.getMem 0x3210) (s.getReg .x31) <<< 57)) = _ ∧
      (rv64_remu (u.getMem 0x3210) (s.getReg .x31) >>> 7) = _
    rw [show u.getMem 0x3200 = _ from hw.1, show u.getMem 0x3208 = _ from hw.2.1,
      show u.getMem 0x3210 = _ from hw.2.2.1, ok.divisor]
    simp only [rcRed, first]
    split
    · obtain ⟨lo, hi, bit⟩ := step1NodeOf_parts a
      exact ⟨lo.symm, hi.symm, bit.symm⟩
    · obtain ⟨lo, hi, bit⟩ := chainNodeOf_parts a
      exact ⟨lo.symm, hi.symm, bit.symm⟩
  have mem : MemEqOutside chainScratch s t :=
    before.trans (MemEqOutside.grow (hashFrame call a 0x3200 h12 (by decide)) (by decide))
  have reqRegs : RegsPreserved (.x3 :: chainClob) s call := SymState.regsPreserved rfl s _
  have redRegs : RegsPreserved (.x12 :: chainClob) u v := SymState.regsPreserved rfl u _
  have testRegs : RegsPreserved chainClob v t := SymState.regsPreserved rfl v _
  have regs : RegsPreserved chainClob s t := by
    intro r hr
    by_cases g : r = .x3
    · subst r
      exact ok.env.gp.symm
    · by_cases d : r = .x12
      · subst r
        exact ok.env.response.symm
      · have hreq : r ∉ .x3 :: chainClob := by simp [g, hr]
        have hred : r ∉ .x12 :: chainClob := by simp [d, hr]
        exact (testRegs r hr).trans ((redRegs r hred).trans
          ((writeHash_getReg call a r).trans (reqRegs r hreq)))
  have env : Env t seed := ok.env.keep (regs _ (by decide)) (regs _ (by decide))
    rfl ((regs _ (by decide)).trans ok.env.requestLen) (MemEqOutside.grow mem (by decide))
  have bh : t.getReg .x16 <<< 40 = BitVec.ofNat 64 (nodeHiBit (rcRed 1 k a)) <<< 40 := by
    rw [value.2.2]
  refine (Run.done a (dec.trans br)).weaken le_rfl le_rfl ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨nextPC, ⟨env, ok.source, value.1,
    value.2.1, bh, fun _ => value.2.2, ok.hdr, ct, ok.limit, (if_neg (show k+1 ≠ 0 by omega)).symm⟩, regs, mem⟩

private def ChainPost (s t : MachineState) (ret : Word) (e : Node) : Prop :=
  t.pc = ret ∧ (t.getReg .x14,t.getReg .x15) = nodeWords e ∧
    t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e) ∧
    RegsPreserved chainClob s t ∧ MemEqOutside chainScratch s t ∧ t.getReg .x31 = 135#64

private theorem fixedChainLoop (seed : BitVec 128) (leaf ci : Nat) (ret : Word)
    (hl : leaf < 422) (hc : ci < 22) :
    ∀ (n k : Nat) (nd : Node) (s : MachineState), k+n = 42 →
      s.pc = (if n = 0 then 0x11c0 else 0x1170) → ChainReady s seed leaf ci k nd ret →
      Run s (chainWireM KIND_F_HT 3 0 leaf ci 1 k n nd) (20*n+1) (152*n+1)
        (fun t e => ChainPost s t 0x11c0 e) := by
  intro n
  induction n with
  | zero =>
    intro k nd s total pc ok
    simp only [chainWireM]
    refine (Run.done nd (Steps.refl s)).weaken (by decide) (by decide) ?_
    rintro t e ⟨ht, he⟩
    subst t
    subst e
    have div : s.getReg .x31 = 135#64 :=
      ok.divisor.trans (if_neg (show k ≠ 0 by omega))
    exact ⟨pc,
      Prod.ext ok.lo ok.hi, ok.bit (by omega), fun _ _ => rfl, fun _ _ => rfl, div⟩
  | succ n ih =>
    intro k nd s total pc ok
    have hk : k < 42 := by omega
    simp only [chainWireM]
    refine ((fixedChainStep pc ok hl hc hk).bind (k' := 20*n+1) (c' := 152*n+1)
      (fun t a post => ?_)).weaken (by omega) (by omega) (fun _ _ h => h)
    obtain ⟨hpc, ready, regs, mem⟩ := post
    have remain : k+1+n = 42 := by omega
    have next : t.pc = (if n = 0 then 0x11c0 else 0x1170) := by
      simp only [hpc, show (k+1 = 42) ↔ (n = 0) by omega]
    exact (ih (k+1) (rcRed 1 k a) t remain next ready).weaken le_rfl le_rfl
      (fun _ _ h => by
        obtain ⟨pc, words, bit, preserved, frame, divisor⟩ := h
        exact ⟨pc, words, bit, regs.trans preserved (fun _ p => p) (fun _ p => p),
          mem.trans frame, divisor⟩)

private theorem runFixedChain {s : MachineState} {seed leaf ci} {ret : Word}
    (pc : s.pc = 0x1164) (env : Env s seed) (hl : leaf < 422) (hc : ci < 22)
    (step0 : s.getReg .x28 = 0#64)
    (hdr : s.getReg .x29 = packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0) (nd : Node)
    (lo : s.getReg .x14 = nodeLo0 nd) (hi : s.getReg .x15 = nodeLo1 nd)
    (bit : s.getReg .x16 <<< 40 = BitVec.ofNat 64 (nodeHiBit nd) <<< 40) :
    Run s (chainM 3 0 leaf ci 0 42 nd) 1106 6650 (fun t e => ChainPost s t 0x11c0 e) := by
  let t := chainSetup.res.toState s
  have pre : Steps image s 3 3 t := path_steps chainSetup trivial (gp_entry env pc)
  have regs : RegsPreserved chainClob s t := by
    intro r hr
    cases r <;> first | rfl | exact env.gp.symm | (exfalso; exact hr (by decide))
  have ready : ChainReady t seed leaf ci 0 nd ret :=
    ⟨env.keep (regs _ (by decide)) (regs _ (by decide)) env.response env.requestLen (fun _ _ => rfl),
      rfl, lo, hi, bit, fun h => absurd rfl h, hdr, step0, rfl, rfl⟩
  have run := fixedChainLoop seed leaf ci ret hl hc 42 0 nd t rfl rfl ready
  rw [chainWireM_F] at run
  exact (Run.pre pre run).weaken (by decide) (by decide) (fun _ _ h =>
    by
      obtain ⟨pc, words, bit, preserved, frame, divisor⟩ := h
      exact ⟨pc, words, bit, regs.trans preserved (fun _ p => p) (fun _ p => p), frame, divisor⟩)

private theorem runOneChain {s : MachineState} {seed leaf sp ret ends}
    (lk : LeafFixed s seed leaf sp ret) (tab : EndTable s leaf ends)
    (pc : s.pc = 0x115c) (hl : leaf < 422) (hc : ends.length < 22) (w : BitVec 128)
    (step0 : s.getReg .x28 = 0#64)
    (seedRegs : (s.getReg .x14,s.getReg .x15) = nodeWords (seedNode w)) :
    Run s (chainM 3 0 leaf ends.length 0 42 (seedNode w)) 1122 6671
      (fun t e => t.pc = 0x11e4 ∧ LeafFixed t seed leaf sp ret ∧ EndTable t leaf (ends ++ [e]) ∧
        t.getReg .x6 = 22#64 ∧
        (∀ a : Word, 0x3400 ≤ a.toNat → a.toNat < 0x3440 → t.getMem a = s.getMem a) ∧
        MemEqOutside scratch s t ∧ t.getReg .x10 = 0x400#64 ∧ t.getReg .x31 = 135#64) := by
  let c := ends.length
  let call := chain.res.toState s
  have pre : Steps image s 2 2 call := path_steps chain trivial (entry s pc)
  have env : Env call seed := lk.env.keep rfl rfl lk.env.response lk.env.requestLen (fun _ _ => rfl)
  have header : call.getReg .x29 = packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf c 0 0 := by
    change (s.getReg .x22 <<< 28) ||| s.getReg .x24 = _
    rw [tab.index, lk.header]
    exact chainHdr leaf c (by omega) hc
  have fixedRun := runFixedChain (s := call) (ret := 0) rfl env hl hc
    step0 header (seedNode w) (congrArg Prod.fst seedRegs) (congrArg Prod.snd seedRegs)
    (by rw [seed_hi]; exact lk.a6.trans (by decide))
  have run : Run call (chainM 3 0 leaf c 0 42 (seedNode w)) 1106 6650
      (fun u e => u.pc = 0x11c0 ∧ (u.getReg .x14,u.getReg .x15) = nodeWords e ∧
        u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e) ∧ RegsPreserved (.x17 :: chainClob) s u ∧
        MemEqOutside chainScratch s u ∧ u.getReg .x31 = 135#64) := by
    refine fixedRun.weaken le_rfl le_rfl ?_
    rintro u e ⟨hpc, words, bit, regs, mem, div⟩
    refine ⟨hpc, words, bit, ?_, mem, div⟩
    intro r hr
    rw [regs r (fun h => hr (by simp [h]))]
    cases r <;> first | rfl | (exfalso; exact hr (by decide))
  rw [← bind_pure (chainM 3 0 leaf c 0 42 (seedNode w))]
  refine (Run.pre pre (run.bind (k' := 10) (c' := 10) fun u e h => ?_)).weaken (by decide) (by decide) (fun _ _ h => h)
  obtain ⟨upc, elo, ebit, regs, hm, div⟩ := h
  let t := save.res.toState u
  have reg : u.getReg .x22 = BitVec.ofNat 64 c := (regs _ (by decide)).trans tab.index
  have lo : (u.getReg .x22 <<< 4) + 0x410 = BitVec.ofNat 64 (0x410+16*c) := by
    rw [reg]; exact slot_addr _ _
  have hi : (u.getReg .x22 <<< 4) + 0x418 = BitVec.ofNat 64 (0x418+16*c) := by
    rw [reg]; exact slot_addr _ _
  have valid : save.res.obligs u := by
    change accessValid ((u.getReg .x22 <<< 4) + 0x418) 8 = true ∧
      accessValid ((u.getReg .x22 <<< 4) + 0x410) 8 = true
    rw [hi, lo]
    constructor <;> (apply accessValid_of_nat _ 8 <;> rw [bv_ofNat_toNat_small (by omega)] <;>
      have hm : MEMORY_BYTES = 16777216 := rfl <;> omega)
  have st : Steps image u 9 9 t :=
    path_steps save valid (pin_entry (entry _ upc) ((regs _ (by decide)).trans lk.env.gp))
  have write (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 (0x418+16*c) then nodeLo1 e
      else if a = BitVec.ofNat 64 (0x410+16*c) then nodeLo0 e else u.getMem a := by
    change (if a = (u.getReg .x22 <<< 4) + 0x418 then u.getReg .x15
      else if a = (u.getReg .x22 <<< 4) + 0x410 then u.getReg .x14 else u.getMem a) = _
    have eLo : u.getReg .x14 = nodeLo0 e := congrArg Prod.fst elo
    have eHi : u.getReg .x15 = nodeLo1 e := congrArg Prod.snd elo
    rw [lo, hi, eLo, eHi]
  have frame : MemEqOutside scratch s t := by
    intro a ha
    have outside := ha (0x410,0x570) (by decide)
    rw [write, if_neg (by intro eq; rw [eq, bv_ofNat_toNat_small (by omega)] at outside; omega),
      if_neg (by intro eq; rw [eq, bv_ofNat_toNat_small (by omega)] at outside; omega)]
    exact hm a (fun x hx => ha x (by
      simp only [chainScratch, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide))
  have savedRegs : RegsPreserved [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,
      .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31] s t := by
    intro r hr
    have eq := regs r (fun h => hr (by
      simp only [chainClob, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    cases r <;> first | exact eq | exact lk.env.gp.symm | exact lk.env.response.symm | (exfalso; exact hr (by decide))
  have ix : t.getReg .x22 = BitVec.ofNat 64 (c + 1) := by
    change u.getReg .x22 + BitVec.ofNat 64 1 = _
    rw [reg,bv_ofNat_add]
  have mask : t.getReg .x25 = packedLeafHeader leaf (ends ++ [e]) := by
    change u.getReg .x25 ||| BinOp.eval .sll (u.getReg .x16) (u.getReg .x22 + 40#64) = _
    have shift : (u.getReg .x22 + 40#64).toNat % 64 = c + 40 := by
      rw [reg, bv_ofNat_add, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega : c+40 < 64)]
    simp only [BinOp.eval, shift, ebit, show u.getReg .x25 = _ from (regs _ (by decide)).trans tab.mask]
    exact packedLeafHeader_append leaf ends e hc
  have oldTable : EndTable u leaf ends :=
    tab.keep (by omega) (regs _ (by decide)) (regs _ (by decide)) (fun addr lower upper =>
      hm addr (fun x hx => by
        simp only [chainScratch, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega))
  have keepCoefs : ∀ a : Word, 0x3400 ≤ a.toNat → a.toNat < 0x3440 → t.getMem a = s.getMem a := by
    intro a ha1 ha2
    rw [write, if_neg (by intro eq; rw [eq, bv_ofNat_toNat_small (by omega)] at ha1; omega),
      if_neg (by intro eq; rw [eq, bv_ofNat_toNat_small (by omega)] at ha1; omega)]
    exact hm a (fun x hx => by
      simp only [chainScratch, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega)
  refine (Run.done e st).weaken (by decide) (by decide) ?_
  rintro z result ⟨rfl, eq⟩
  subst result
  have a6 : t.getReg .x16 <<< 40 = 0#64 := by
    change (BinOp.eval .sll (u.getReg .x16) (u.getReg .x22 + 40#64)) <<< 40 = 0#64
    have shift : (u.getReg .x22 + 40#64).toNat % 64 = c + 40 := by
      rw [reg, bv_ofNat_add, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega : c+40 < 64)]
    simp only [BinOp.eval, shift]
    exact shl_shl40_zero _ _ (by omega)
  exact ⟨rfl, lk.keepA savedRegs frame a6, table_append e oldTable hc ix mask write, rfl,
    keepCoefs, frame, rfl, div⟩

private theorem sra63_eq_neg_shr63 (w : Word) :
    BinOp.eval .sra w 63#64 = 0#64 - (w >>> 63) := by
  have h1 : w.sshiftRight 63 = if w.msb then BitVec.allOnes 64 else 0#64 := by
    ext i hi
    have hmsb : w[63] = w.msb := by rw [BitVec.msb_eq_getLsbD_last]; rfl
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · cases hm : w.msb <;>
        simp only [BitVec.getElem_sshiftRight, BitVec.getElem_allOnes, BitVec.getElem_zero,
          Nat.add_zero, show (63 : Nat) < 64 by decide, ↓reduceDIte, hmsb, hm, ↓reduceIte, Bool.false_eq_true]
    · cases hm : w.msb <;>
        simp only [BitVec.getElem_sshiftRight, BitVec.getElem_allOnes, BitVec.getElem_zero,
          show ¬(63 + i < 64) by omega, ↓reduceDIte, hm, ↓reduceIte, Bool.false_eq_true]
  have h2 : w >>> 63 = if w.msb then 1#64 else 0#64 := by
    ext i hi
    have hmsb : w[63] = w.msb := by rw [BitVec.msb_eq_getLsbD_last]; rfl
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · cases hm : w.msb <;> simp [BitVec.getElem_ushiftRight, hmsb, hm]
    · have hge : w.getLsbD (63 + i) = false := by
        rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      cases hm : w.msb <;> simp [BitVec.getElem_ushiftRight, hge, show i ≠ 0 by omega]
  change w.sshiftRight ((63#64 : Word).toNat % 64) = 0#64 - (w >>> 63)
  rw [show (63#64 : Word).toNat % 64 = 63 from rfl, h1, h2]
  cases w.msb <;> rfl

private theorem gfMulX_lo_sra (v : BitVec 128) :
    (v.extractLsb' 0 64 <<< 1) ^^^ (BinOp.eval .sra (v.extractLsb' 64 64) 63#64 &&& 0x87#64) =
      (gfMulX v).extractLsb' 0 64 := by
  rw [sra63_eq_neg_shr63, gfMulX_lo]

private def gfClob : List Reg := [.x6, .x7, .x14, .x15, .x28, .x29, .x30, .x31]

private theorem gfMulSmall_zero : ∀ (k : Nat) (v : BitVec 128), gfMulSmall k v 0 = 0#128 := by
  intro k
  induction k with
  | zero => intro v; rfl
  | succ k ih => intro v; simp [gfMulSmall, ih]

private theorem gfmulIter {s : MachineState} {p v : BitVec 128} {c : Nat}
    (pc : s.pc = 0x1118) (hc : c < 32)
    (hp0 : s.getReg .x6 = p.extractLsb' 0 64) (hp1 : s.getReg .x7 = p.extractLsb' 64 64)
    (hv0 : s.getReg .x14 = v.extractLsb' 0 64) (hv1 : s.getReg .x15 = v.extractLsb' 64 64)
    (hcrem : s.getReg .x28 = BitVec.ofNat 64 c) :
    let p' := p ^^^ (if c % 2 = 1 then v else 0#128)
    let st := if c % 2 = 1 then 13 else 11
    ∃ t, Steps image s st st t ∧
      t.pc = (if c / 2 = 0 then 0x114c else 0x1118) ∧
      t.getReg .x6 = p'.extractLsb' 0 64 ∧ t.getReg .x7 = p'.extractLsb' 64 64 ∧
      t.getReg .x14 = (gfMulX v).extractLsb' 0 64 ∧ t.getReg .x15 = (gfMulX v).extractLsb' 64 64 ∧
      t.getReg .x28 = BitVec.ofNat 64 (c / 2) ∧
      RegsPreserved gfClob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  dsimp only
  let s1 := gfmulBit.res.toState s
  have hst1 : Steps image s 2 2 s1 :=
    block_steps gfmulBit (atPC _ 70 rfl (by decide)) trivial (entry s pc)
  have hbit : (BitVec.ofNat 64 c &&& 1#64) = BitVec.ofNat 64 (c % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : Word).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)]
  have hmid : ∃ s2, Steps image s1 (if c % 2 = 1 then 2 else 0) (if c % 2 = 1 then 2 else 0) s2 ∧
      s2.pc = 0x1128 ∧
      s2.getReg .x6 = (p ^^^ (if c % 2 = 1 then v else 0#128)).extractLsb' 0 64 ∧
      s2.getReg .x7 = (p ^^^ (if c % 2 = 1 then v else 0#128)).extractLsb' 64 64 ∧
      s2.getReg .x14 = v.extractLsb' 0 64 ∧ s2.getReg .x15 = v.extractLsb' 64 64 ∧
      s2.getReg .x28 = BitVec.ofNat 64 c ∧
      RegsPreserved gfClob s s2 ∧ (∀ a, s2.getMem a = s.getMem a) := by
    by_cases hodd : c % 2 = 1
    · have hs1pc : s1.pc = 0x1120 := by
        change (if (s.getReg .x28 &&& 1#64) == 0#64 then (0x1128 : Word) else 0x1120) = _
        rw [hcrem, hbit, hodd]; decide
      let s2 := gfmulXor.res.toState s1
      have hst2 : Steps image s1 2 2 s2 := path_steps gfmulXor trivial (entry s1 hs1pc)
      refine ⟨s2, by simpa [hodd] using hst2, rfl, ?_, ?_, hv0, hv1, hcrem,
        fun r hr => by cases r <;> first | rfl | (exfalso; exact hr (by decide)), fun _ => rfl⟩
      · change s.getReg .x6 ^^^ s.getReg .x14 = _; rw [hp0, hv0, if_pos hodd, xor128_lo]
      · change s.getReg .x7 ^^^ s.getReg .x15 = _; rw [hp1, hv1, if_pos hodd, xor128_hi]
    · have heven : c % 2 = 0 := by omega
      have hs1pc : s1.pc = 0x1128 := by
        change (if (s.getReg .x28 &&& 1#64) == 0#64 then (0x1128 : Word) else 0x1120) = _
        rw [hcrem, hbit, heven]; decide
      refine ⟨s1, by simpa [hodd] using Steps.refl s1, hs1pc, ?_, ?_, hv0, hv1, hcrem,
        fun r hr => by cases r <;> first | rfl | (exfalso; exact hr (by decide)), fun _ => rfl⟩
      · rw [if_neg hodd, BitVec.xor_zero]; exact hp0
      · rw [if_neg hodd, BitVec.xor_zero]; exact hp1
  obtain ⟨s2, hst2, hs2pc, hs2_6, hs2_7, hs2_14, hs2_15, hs2_28, hs2r, hs2m⟩ := hmid
  let s3 := gfmulStep.res.toState s2
  have hst3 : Steps image s2 8 8 s3 := path_steps gfmulStep trivial (entry s2 hs2pc)
  let t := gfmulLoopBr.res.toState s3
  have hst4 : Steps image s3 1 1 t :=
    block_steps gfmulLoopBr (atPC _ 82 rfl (by decide)) trivial (entry s3 rfl)
  have ht28 : s3.getReg .x28 = BitVec.ofNat 64 (c / 2) := by
    change s2.getReg .x28 >>> 1 = _
    rw [hs2_28]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega),
      Nat.shiftRight_eq_div_pow]
  have ht14 : s3.getReg .x14 = (gfMulX v).extractLsb' 0 64 := by
    change (s2.getReg .x14 <<< 1) ^^^ (BinOp.eval .sra (s2.getReg .x15) 63#64 &&& 0x87#64) = _
    rw [hs2_14, hs2_15, gfMulX_lo_sra]
  have ht15 : s3.getReg .x15 = (gfMulX v).extractLsb' 64 64 := by
    change (s2.getReg .x15 <<< 1) ||| (s2.getReg .x14 >>> 63) = _
    rw [hs2_14, hs2_15, gfMulX_hi]
  have htpc : t.pc = (if c / 2 = 0 then 0x114c else 0x1118) := by
    simp only [t, Result.toState, SymState.toState_pc, gfmulLoopBr.res, E.eval, CmpOp.eval, ht28]
    by_cases hk0 : c / 2 = 0
    · simp [hk0]
    · have hne := ofNat64_ne (a := c / 2) (b := 0) (by omega) (by decide) hk0
      simp only [bne_iff_ne.mpr hne, if_true, if_neg hk0]; rfl
  have hr3 : RegsPreserved gfClob s2 s3 := SymState.regsPreserved rfl s2 _
  have hr4 : RegsPreserved gfClob s3 t := SymState.regsPreserved rfl s3 _
  have hstTot := ((hst1.trans hst2).trans hst3).trans hst4
  refine ⟨t, Steps.of_eq hstTot (by split_ifs <;> omega) (by split_ifs <;> omega), htpc,
    (by simp only [t, s3, Result.toState, SymState.toState_getReg, gfmulLoopBr.res, gfmulStep.res, RegFile.get, E.eval, hs2_6]),
    (by simp only [t, s3, Result.toState, SymState.toState_getReg, gfmulLoopBr.res, gfmulStep.res, RegFile.get, E.eval, hs2_7]),
    (by simp only [t, Result.toState, SymState.toState_getReg, gfmulLoopBr.res, RegFile.get, E.eval, ht14]),
    (by simp only [t, Result.toState, SymState.toState_getReg, gfmulLoopBr.res, RegFile.get, E.eval, ht15]),
    (by simp only [t, Result.toState, SymState.toState_getReg, gfmulLoopBr.res, RegFile.get, E.eval, ht28]),
    fun r hr => (hr4 r hr).trans ((hr3 r hr).trans (hs2r r hr)),
    fun a => hs2m a⟩

-- The loop stops once the remaining multiplier is zero; it always runs at least once.
private theorem gfmulLoop :
    ∀ (n c : Nat) (p v : BitVec 128) (s : MachineState),
      c < 2 ^ (n + 1) → c < 32 →
      s.pc = 0x1118 →
      s.getReg .x6 = p.extractLsb' 0 64 → s.getReg .x7 = p.extractLsb' 64 64 →
      s.getReg .x14 = v.extractLsb' 0 64 → s.getReg .x15 = v.extractLsb' 64 64 →
      s.getReg .x28 = BitVec.ofNat 64 c →
      ∃ t st, st ≤ 13 * (n + 1) ∧ Steps image s st st t ∧
        t.pc = 0x114c ∧
        t.getReg .x6 = (p ^^^ gfMulSmall (n + 1) v c).extractLsb' 0 64 ∧
        t.getReg .x7 = (p ^^^ gfMulSmall (n + 1) v c).extractLsb' 64 64 ∧
        t.getReg .x28 = 0#64 ∧
        RegsPreserved gfClob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro c p v s hn hc hpc hp0 hp1 hv0 hv1 hcrem
    obtain ⟨u, hst1, hupc, hu6, hu7, _, _, hu28, hur, hum⟩ :=
      gfmulIter hpc hc hp0 hp1 hv0 hv1 hcrem
    have hc2 : c < 2 := by simpa using hn
    have hz : c / 2 = 0 := by omega
    have hsm : gfMulSmall (0 + 1) v c = (if c % 2 = 1 then v else 0#128) := by
      show (if c % 2 = 1 then v else 0#128) ^^^ 0#128 = _
      exact BitVec.xor_zero
    rw [hsm]
    refine ⟨u, if c % 2 = 1 then 13 else 11, by split_ifs <;> omega, hst1,
      by rw [hupc, if_pos hz], hu6, hu7, by rw [hu28, hz], hur, hum⟩
  | succ n ih =>
    intro c p v s hn hc hpc hp0 hp1 hv0 hv1 hcrem
    obtain ⟨u, hst1, hupc, hu6, hu7, hu14, hu15, hu28, hur, hum⟩ :=
      gfmulIter hpc hc hp0 hp1 hv0 hv1 hcrem
    by_cases hz : c / 2 = 0
    · have hsm : gfMulSmall (n + 1 + 1) v c = (if c % 2 = 1 then v else 0#128) := by
        rw [gfMulSmall, hz, gfMulSmall_zero, BitVec.xor_zero]
      rw [hsm]
      refine ⟨u, if c % 2 = 1 then 13 else 11, by split_ifs <;> omega, hst1,
        by rw [hupc, if_pos hz], hu6, hu7, by rw [hu28, hz], hur, hum⟩
    · have hupc' : u.pc = 0x1118 := by rw [hupc, if_neg hz]
      have hlt : c / 2 < 2 ^ (n + 1) := by
        rw [Nat.pow_succ] at hn
        omega
      obtain ⟨t, st2, hst2Le, hst2, htpc, ht6, ht7, ht28, htr, htm⟩ :=
        ih (c / 2) (p ^^^ if c % 2 = 1 then v else 0#128) (gfMulX v) u hlt (by omega)
          hupc' hu6 hu7 hu14 hu15 hu28
      have hassoc : (p ^^^ if c % 2 = 1 then v else 0#128) ^^^ gfMulSmall (n + 1) (gfMulX v) (c / 2) =
          p ^^^ gfMulSmall (n + 1 + 1) v c := by
        simp only [gfMulSmall, BitVec.xor_assoc]
      rw [hassoc] at ht6 ht7
      refine ⟨t, (if c % 2 = 1 then 13 else 11) + st2, by split_ifs <;> omega, hst1.trans hst2,
        htpc, ht6, ht7, ht28, fun r hr => (htr r hr).trans (hur r hr), fun a => (htm a).trans (hum a)⟩

private theorem hornerStep {s : MachineState} {acc coef : BitVec 128} {ptr : Word} {c : Nat}
    (pc : s.pc = 0x110c) (hptr : ptr = 0x3420#64 ∨ ptr = 0x3410#64 ∨ ptr = 0x3400#64) (hc : c < 22)
    (h14 : s.getReg .x14 = acc.extractLsb' 0 64) (h15 : s.getReg .x15 = acc.extractLsb' 64 64)
    (h20 : s.getReg .x20 = ptr) (h21 : s.getReg .x21 = 0x3400#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 c)
    (hmem0 : s.getMem ptr = coef.extractLsb' 0 64)
    (hmem1 : s.getMem (ptr + 8) = coef.extractLsb' 64 64) :
    ∃ t st, st ≤ 80 ∧ Steps image s st st t ∧
      t.pc = (if ptr = 0x3400#64 then 0x115c else 0x110c) ∧
      t.getReg .x14 = (gfMulSmall 5 acc c ^^^ coef).extractLsb' 0 64 ∧
      t.getReg .x15 = (gfMulSmall 5 acc c ^^^ coef).extractLsb' 64 64 ∧
      t.getReg .x20 = ptr + (-16 : Word) ∧ t.getReg .x28 = 0#64 ∧
      RegsPreserved (.x20 :: gfClob) s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hobl1 : gfmulInit.res.obligs s := by
    change accessValid (s.getReg .x20 + 8) 8 = true ∧ accessValid (s.getReg .x20 + 0#64) 8 = true
    rw [h20]; rcases hptr with rfl | rfl | rfl <;> decide
  let s1 := gfmulInit.res.toState s
  have hst1 : Steps image s 3 3 s1 := path_steps gfmulInit hobl1 (entry s pc)
  have hs1_6 : s1.getReg .x6 = coef.extractLsb' 0 64 := by
    change s.getMem (s.getReg .x20) = _
    rw [h20, hmem0]
  have hs1_7 : s1.getReg .x7 = coef.extractLsb' 64 64 := by
    change s.getMem (s.getReg .x20 + 8) = _
    rw [h20, hmem1]
  have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 c := h22
  obtain ⟨s2, stM, hstMLe, hstM, hs2pc, hs2_6, hs2_7, hs2_28, hs2r, hs2m⟩ :=
    gfmulLoop 4 c coef acc s1 (show c < 2 ^ (4 + 1) by norm_num; omega) (by omega) rfl hs1_6 hs1_7 h14 h15 hs1_28
  have hs2_20 : s2.getReg .x20 = ptr := (hs2r .x20 (by decide)).trans h20
  have hs2_21 : s2.getReg .x21 = 0x3400#64 := (hs2r .x21 (by decide)).trans h21
  let s3 := hornerXor.res.toState s2
  have hst3 : Steps image s2 3 3 s3 := path_steps hornerXor trivial (entry s2 hs2pc)
  let t := hornerLoopBr.res.toState s3
  have hst4 : Steps image s3 1 1 t :=
    block_steps hornerLoopBr (atPC _ 86 rfl (by decide)) trivial (entry s3 rfl)
  have ht14 : t.getReg .x14 = (gfMulSmall 5 acc c ^^^ coef).extractLsb' 0 64 := by
    change s2.getReg .x6 = _
    rw [hs2_6, BitVec.xor_comm]
  have ht15 : t.getReg .x15 = (gfMulSmall 5 acc c ^^^ coef).extractLsb' 64 64 := by
    change s2.getReg .x7 = _
    rw [hs2_7, BitVec.xor_comm]
  have ht20 : t.getReg .x20 = ptr + (-16 : Word) := by
    change s2.getReg .x20 + (-16 : Word) = _; rw [hs2_20]
  have ht28 : t.getReg .x28 = 0#64 := hs2_28
  have htpc : t.pc = (if ptr = 0x3400#64 then 0x115c else 0x110c) := by
    change (if !(BitVec.ult (s2.getReg .x20 + (-16 : Word)) (s2.getReg .x21)) then (0x110c : Word) else 0x115c) = _
    rw [hs2_20, hs2_21]
    rcases hptr with rfl | rfl | rfl <;> decide
  have hr1 : RegsPreserved (.x20 :: gfClob) s s1 := SymState.regsPreserved rfl s _
  have hr3 : RegsPreserved (.x20 :: gfClob) s2 s3 := SymState.regsPreserved rfl s2 _
  have hr4 : RegsPreserved (.x20 :: gfClob) s3 t := SymState.regsPreserved rfl s3 _
  have hpr : RegsPreserved (.x20 :: gfClob) s t := fun r hr =>
    (hr4 r hr).trans ((hr3 r hr).trans ((hs2r r (fun h => hr (List.mem_cons_of_mem _ h))).trans (hr1 r hr)))
  have hm1 : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
  refine ⟨t, 3 + stM + 3 + 1, by omega, ((hst1.trans hstM).trans hst3).trans hst4,
    htpc, ht14, ht15, ht20, ht28, hpr, fun a => (hs2m a).trans (hm1 a)⟩

private theorem evalPisStart {s : MachineState} {seed leaf sp ret ends a0 a1 a2 a3}
    (lk : LeafFixed s seed leaf sp ret) (tab : EndTable s leaf ends)
    (hcoefs : CoefsAt s a0 a1 a2 a3) (pc : s.pc = 0x10fc) (hc : ends.length < 22) :
    ∃ t st, st ≤ 245 ∧ Steps image s st st t ∧
      t.pc = 0x115c ∧ t.getReg .x28 = 0#64 ∧
      LeafFixed t seed leaf sp ret ∧ EndTable t leaf ends ∧ CoefsAt t a0 a1 a2 a3 ∧
      (t.getReg .x14, t.getReg .x15) = nodeWords (seedNode (pisStart a0 a1 a2 a3 ends.length)) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  let c := ends.length
  let s1 := hornerInit.res.toState s
  have hst1 : Steps image s 4 4 s1 := path_steps hornerInit trivial (gp_entry lk.env pc)
  obtain ⟨s2, st2, hst2Le, hst2, hs2pc, hs2_14, hs2_15, hs2_20, _, hs2r, hs2m⟩ :=
    hornerStep (s := s1) (acc := a3) (coef := a2) (ptr := 0x3420#64) (c := c)
      rfl (Or.inl rfl) hc hcoefs.c3lo hcoefs.c3hi rfl rfl tab.index hcoefs.c2lo hcoefs.c2hi
  have hs2pc' : s2.pc = 0x110c := by simpa using hs2pc
  have hs2_20' : s2.getReg .x20 = 0x3410#64 := by rw [hs2_20]; decide
  obtain ⟨s3, st3, hst3Le, hst3, hs3pc, hs3_14, hs3_15, hs3_20, _, hs3r, hs3m⟩ :=
    hornerStep (s := s2) (acc := gfMulSmall 5 a3 c ^^^ a2) (coef := a1) (ptr := 0x3410#64) (c := c)
      hs2pc' (Or.inr (Or.inl rfl)) hc hs2_14 hs2_15 hs2_20'
      ((hs2r .x21 (by decide)).trans rfl) ((hs2r .x22 (by decide)).trans tab.index)
      ((hs2m _).trans hcoefs.c1lo) ((hs2m _).trans hcoefs.c1hi)
  have hs3pc' : s3.pc = 0x110c := by simpa using hs3pc
  have hs3_20' : s3.getReg .x20 = 0x3400#64 := by rw [hs3_20]; decide
  obtain ⟨t, st4, hst4Le, hst4, hs4pc, hs4_14, hs4_15, _, hs4_28, hs4r, hs4m⟩ :=
    hornerStep (s := s3) (acc := gfMulSmall 5 (gfMulSmall 5 a3 c ^^^ a2) c ^^^ a1) (coef := a0) (ptr := 0x3400#64) (c := c)
      hs3pc' (Or.inr (Or.inr rfl)) hc hs3_14 hs3_15 hs3_20'
      ((hs3r .x21 (by decide)).trans ((hs2r .x21 (by decide)).trans rfl))
      ((hs3r .x22 (by decide)).trans ((hs2r .x22 (by decide)).trans tab.index))
      ((hs3m _).trans ((hs2m _).trans hcoefs.c0lo)) ((hs3m _).trans ((hs2m _).trans hcoefs.c0hi))
  have hs4pc' : t.pc = 0x115c := by simpa using hs4pc
  have hmem : ∀ a, t.getMem a = s.getMem a := fun a => (hs4m a).trans ((hs3m a).trans (hs2m a))
  have hreg : RegsPreserved [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x17,
      .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31] s t := by
    intro r hr
    have hnot : r ∉ .x20 :: gfClob := fun h => hr (by
      simp only [gfClob, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have hr4 := hs4r r hnot
    have hr3 := hs3r r hnot
    have hr2 := hs2r r hnot
    rw [hr4, hr3, hr2]
    cases r <;> first | rfl | exact lk.env.gp.symm | (exfalso; exact hr (by decide))
  have h22 : t.getReg .x22 = s.getReg .x22 :=
    (hs4r .x22 (by decide)).trans ((hs3r .x22 (by decide)).trans (hs2r .x22 (by decide)))
  have h25 : t.getReg .x25 = s.getReg .x25 :=
    (hs4r .x25 (by decide)).trans ((hs3r .x25 (by decide)).trans (hs2r .x25 (by decide)))
  have hseed : (t.getReg .x14, t.getReg .x15) = nodeWords (seedNode (pisStart a0 a1 a2 a3 c)) := by
    have hparts := Machine.MemPreds.seedNode_parts (pisStart a0 a1 a2 a3 c)
    exact Prod.ext (hs4_14.trans hparts.1.symm) (hs4_15.trans hparts.2.1.symm)
  refine ⟨t, 4 + st2 + st3 + st4, by omega, ((hst1.trans hst2).trans hst3).trans hst4,
    hs4pc', hs4_28, lk.keep hreg (fun a _ => hmem a), tab.keep (by omega) h22 h25 (fun a _ _ => hmem a),
    hcoefs.keep (fun a _ _ => hmem a), hseed, hmem⟩

private theorem closeChain {s : MachineState} {seed leaf sp ret ends : _}
    (lk : LeafFixed s seed leaf sp ret) (tab : EndTable s leaf ends) (pc : s.pc = 0x11e4)
    (limit : s.getReg .x6 = 22#64) (c : ends.length ≤ 22) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if ends.length = 22 then 0x11e8 else 0x10fc) ∧ LeafFixed t seed leaf sp ret ∧
      EndTable t leaf ends ∧ MemEqOutside scratch s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x31 = s.getReg .x31 := by
  let t := finishChains.res.toState s
  have step : Steps image s 1 1 t :=
    block_steps finishChains (atPC _ 121 rfl (by decide)) trivial (entry s pc)
  have next : t.pc = (if ends.length = 22 then 0x11e8 else 0x10fc) := by
    change (if s.getReg .x22 != s.getReg .x6 then (0x10fc : Word) else 0x11e8) = _
    rw [tab.index, limit]
    by_cases h : ends.length = 22
    · simp [h]
    · have ne := ofNat64_ne (a := ends.length) (b := 22) (by omega) (by decide) h
      simp only [bne_iff_ne.mpr ne, if_true, if_neg h]
  have regs : RegsPreserved [] s t := SymState.regsPreserved rfl s _
  exact ⟨t, step, next, lk.keep (fun r _ => regs r (List.not_mem_nil)) (fun _ _ => rfl),
    tab.keep c rfl rfl (fun _ _ _ => rfl), fun _ _ => rfl, fun _ => rfl, rfl, rfl⟩

private theorem chainLoop (seed : BitVec 128) (leaf : Nat) (sp ret : Word) (a0 a1 a2 a3 : BitVec 128)
    (hl : leaf < 422) :
    ∀ rem c (ends : List Node) (s : MachineState), c + rem = 22 → ends.length = c →
      s.pc = (if rem = 0 then 0x11e8 else 0x10fc) → (rem = 0 → s.getReg .x10 = 0x400#64 ∧ s.getReg .x31 = 135#64) →
      LeafFixed s seed leaf sp ret → EndTable s leaf ends → CoefsAt s a0 a1 a2 a3 →
      Run s (leafChainsM 3 0 leaf a0 a1 a2 a3 42 none c rem ends.reverse [])
        (1370 * rem) (6920 * rem)
        (fun t res => t.pc = 0x11e8 ∧ LeafFixed t seed leaf sp ret ∧ EndTable t leaf res.1 ∧
          res.1.length = 22 ∧ res.2 = [] ∧ MemEqOutside scratch s t ∧ t.getReg .x10 = 0x400#64 ∧ t.getReg .x31 = 135#64) := by
  intro rem
  induction rem with
  | zero =>
    intro c ends s hsum hlen hpc src lk tab _
    simp only [leafChainsM, List.reverse_reverse, List.reverse_nil]
    refine (Run.done (ends, []) (Steps.refl s)).weaken (by decide) (by decide) ?_
    rintro t result ⟨heq, ansEq⟩
    subst t; subst result
    exact ⟨hpc, lk, tab, by change ends.length = 22; omega, rfl, MemEqOutside.refl _ s, src rfl⟩
  | succ rem ih =>
    intro c ends s hsum hlen hpc _ lk tab hcoefs
    simp only [leafChainsM, chainWithSave, bind_assoc, pure_bind]
    obtain ⟨u, stP, hstPLe, hstP, hupc, hu8, ulk, utab, ucoefs, useed, umem⟩ :=
      evalPisStart lk tab hcoefs (by simpa using hpc) (by omega)
    have hrunC := runOneChain ulk utab hupc hl (by omega) (pisStart a0 a1 a2 a3 c) hu8
      (by simpa [hlen] using useed)
    rw [hlen] at hrunC
    refine (Run.pre hstP (hrunC.bind (k' := 1 + 1370 * rem) (c' := 1 + 6920 * rem) fun d e hd => ?_)).weaken
      (by omega) (by omega) (fun _ _ h => h)
    obtain ⟨dpc, dlk, dtab, dlim, dcoefsKeep, dmem, dsrc, ddiv⟩ := hd
    let ends1 := ends ++ [e]
    have len1 : ends1.length = c + 1 := by simp [ends1, hlen]
    obtain ⟨last, lastPath, lpc, llk, ltab, lmem, lmemAll, lsrc, ldiv⟩ :=
      closeChain (ends := ends1) dlk dtab dpc dlim (by omega)
    have lpc' : last.pc = if rem = 0 then 0x11e8 else 0x10fc := by
      simpa only [show ends1.length = 22 ↔ rem = 0 by omega] using lpc
    have lcoefs : CoefsAt last a0 a1 a2 a3 :=
      (ucoefs.keep dcoefsKeep).keep (fun a _ _ => lmemAll a)
    have after := ih (c + 1) ends1 last (by omega) len1 lpc'
      (fun _ => ⟨lsrc.trans dsrc, ldiv.trans ddiv⟩) llk ltab lcoefs
    have reorder : ends1.reverse = e :: ends.reverse := by simp [ends1]
    rw [reorder] at after
    have humem : MemEqOutside scratch s u := fun a _ => umem a
    refine (after.pre lastPath).weaken (by omega) (by omega) ?_
    intro z result hz
    obtain ⟨zpc, zfixed, ztable, zlen, saved, zframe, zsrc, zdiv⟩ := hz
    exact ⟨zpc, zfixed, ztable, zlen, saved,
      humem.trans (dmem.trans (lmem.trans zframe)), zsrc, zdiv⟩

private theorem leafPacketHeader (leaf : Nat) (ends : List Node) (hl : leaf < 512)
    (len : ends.length ≤ 22) :
    packedLeafHeader leaf ends =
      packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 leaf 0 0 (hiMaskOf ends) := by
  have hMask : hiMaskOf ends < 2 ^ 24 := lt_of_lt_of_le
    (ShrincsGolfCandidate.M167_2832.Machine.MemPreds.hiMaskOf_lt_pow ends) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← ShrincsGolfCandidate.M167_2832.Machine.MemPreds.packHdr0_wotsLeaf 3 leaf (hiMaskOf ends) (by decide) (by omega) hMask]
  let bits : Word := BitVec.ofNat 64 (hiMaskOf ends) <<< 40
  let loc : Word := BitVec.ofNat 64 leaf <<< 16
  change (bits ||| 256#64) ||| (0x3000#64 ||| loc) = ((256#64 ||| 0x3000#64) ||| loc) ||| bits
  rw [BitVec.or_comm bits 256#64, orSwap 256#64 bits (0x3000#64 ||| loc),
    ← BitVec.or_assoc 256#64 0x3000#64 loc]


-- The traversal enters a subtree at its first leaf and retains the index of
-- its last leaf on return. Only the transition to a right child advances it.
private def firstLeafIndex (h b : Nat) : Nat := b * 2^h

private def lastLeafIndex (h b : Nat) : Nat := (b+1) * 2^h - 1

private structure TreePost (s t : MachineState) (seed : BitVec 128) (h b : Nat)
    (sp ret : Word) (raw : BitVec 256) : Prop where
  pc : t.pc = ret
  env : Env t seed
  stack : t.getReg .x2 = sp
  height : t.getReg .x18 = BitVec.ofNat 64 h
  index : t.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex h b)
  lo : t.getReg .x14 = nodeLo0 (merkleNodeOf (nodeE h) raw)
  hi : h < 9 → t.getReg .x15 = nodeLo1 (merkleNodeOf (nodeE h) raw)
  raw0 : t.getReg .x14 = raw.extractLsb' 0 64
  frame : ∀ a : Word, sp.toNat ≤ a.toNat → t.getMem a = s.getMem a
  a6 : t.getReg .x16 <<< 40 = 0#64

private theorem scratch_below (sp : Word) (hsp : 0x4000 ≤ sp.toNat) (a : Word) (ha : sp.toNat ≤ a.toNat) :
    ∀ e ∈ scratch, a.toNat < e.1 ∨ e.2 ≤ a.toNat := by
  intro e he
  have bound : ∀ e ∈ scratch, e.2 ≤ 0x4000 := by decide
  exact Or.inr ((bound e he).trans (hsp.trans ha))

private theorem leafRepBase (leaf : Nat) (hl : leaf < 512) :
    leafHdr leaf ||| 256#64 = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 leaf 0 0 0 := by
  have h := leafPacketHeader leaf [] hl (by simp)
  have m0 : hiMaskOf ([] : List Node) = 0 := rfl
  rw [m0] at h
  rw [← h]
  unfold packedLeafHeader packedLeafMask
  rw [m0, show (BitVec.ofNat 64 0 <<< 40 : Word) ||| 256#64 = 256#64 by decide]
  exact BitVec.or_comm _ _

private theorem endpointWord_of_lt {ends : List Node} (j : Nat) (h : j / 2 < ends.length) :
    nodesPayloadWord ends j =
      if j % 2 = 0 then nodeLo0 (ends.getD (j / 2) 0) else nodeLo1 (ends.getD (j / 2) 0) := by
  simp [nodesPayloadWord, List.getD_eq_getElem?_getD, h]

private theorem endpointWord_of_le {ends : List Node} (j : Nat) (h : ends.length ≤ j / 2) :
    nodesPayloadWord ends j = 0 := by
  simp only [nodesPayloadWord, List.getElem?_eq_none h]

set_option maxHeartbeats 400000 in
private theorem leafHash {s : MachineState} {seed leaf sp ret} {ends : List Node}
    (lk : LeafFixed s seed leaf sp ret) (hl : leaf < 512) (len : ends.length ≤ 22)
    (retAl : ret.toNat % 4 = 0) (hsp : 0x4000 ≤ sp.toNat) (pc : s.pc = 0x11e8)
    (hs : s.getReg .x10 = 0x400#64)
    (mask : s.getReg .x25 = packedLeafHeader leaf ends)
    (zero1 : s.getMem (0x400 + 8) = 0#64)
    (data : ∀ j < 46, s.getMem (0x400 + BitVec.ofNat 64 (16+8*j)) = nodesPayloadWord ends j) :
    Run s (Scheme.htLeafHashM 3 0 leaf ends) 70 1300
      (fun z r => TreePost s z seed 0 leaf sp ret r) := by
  let call := compressFull.res.toState s
  have lead : Steps image s 2 2 call :=
    path_steps compressFull trivial (pin_entry (gp_entry lk.env pc) hs)
  have fetchCall : fetch image call = some (.base .ECALL) := path_ecall compressFull trivial rfl
  have h10 : call.getReg .x10 = 0x400#64 := rfl
  have h11 : call.getReg .x11 = BitVec.ofNat 64 (64 * 6) := rfl
  have h12 : call.getReg .x12 = 0x3200#64 := lk.env.response
  have service : call.getReg .x5 = 0#64 := lk.env.service
  have valid := hashArgumentsValid_of call 0x400 0x3200 6 h10 h11 h12 (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have word0 : call.getMem 0x400 = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 leaf 0 0 (hiMaskOf ends) := by
    have eq : call.getMem 0x400 = s.getReg .x25 := rfl
    rw [eq, mask]
    exact leafPacketHeader leaf ends hl len
  have memOther (a : Word) (ne : a ≠ 0x400) : call.getMem a = s.getMem a := by
    change (if a = 0x400 then _ else _) = _
    rw [if_neg ne]
    rfl
  have src4 : (0x400 : Word).toNat = 1024 := rfl
  have srcMem (j : Nat) :
      (0x400 : Word) + BitVec.ofNat 64 (8*j) = BitVec.ofNat 64 ((0x400 : Word).toNat + 8*j) :=
    bv_ofNat_add _ _
  have packet : hashInput call = wireWotsLeaf 3 0 leaf ends := by
    rw [hashInput_of_memory call 0x400 6 (by decide) h10 h11 (by decide) (by decide)]
    unfold wireWotsLeaf wireCircuit
    apply mkQuery_congr
    intro j hj
    change j < 48 at hj
    by_cases zero : j = 0
    · subst j
      change call.getMem ((0x400 : Word) + 0#64) = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 leaf 0 0 (hiMaskOf ends)
      rw [BitVec.add_zero]
      exact word0
    have ne : (0x400 : Word) + BitVec.ofNat 64 (8*j) ≠ (0x400 : Word) := by
      intro eq
      have addr := congrArg BitVec.toNat eq
      have fit : (0x400 : Word).toNat + 8*j < 0x10000000 := by omega
      rw [srcMem j, bv_ofNat_toNat_small fit] at addr
      omega
    rw [memOther _ ne, if_neg zero]
    by_cases one : j = 1
    · subst j
      exact zero1
    rw [if_neg one, show 8*j = 16 + 8*(j - 2) by omega]
    exact data (j-2) (by omega)
  simp only [Scheme.htLeafHashM, Scheme.repHashM, Machine.RepSpecs.htLeafExtra_eq_one]
  refine (Run.pre lead ((Run.hash fetchCall service valid packet).bind (k' := 42) (c' := 402)
      fun u ans eq => ?_)).weaken (by decide) (by change 2 + (130 * 6 + 402) ≤ 1300; decide) (fun _ _ h => h)
  subst u
  let u := writeHash call ans
  let v := leafTail.res.toState u
  have tail : Steps image u 2 2 v := path_steps leafTail trivial (entry u (by rw [writeHash_pc]; rfl))
  have memS : MemEqOutside scratch s call := staticFrame _ _ _ (by decide)
  have memU : MemEqOutside scratch call u :=
    MemEqOutside.grow (hashFrame call ans 0x3200 h12 (by decide)) (big := scratch) (by decide)
  have memV : MemEqOutside scratch u v := staticFrame leafTail.res u scratch (by decide)
  have sv : MemEqOutside scratch s v := memS.trans (memU.trans memV)
  have clean (a : Word) (ha : a ∈ zeros) : v.getMem a = 0#64 :=
    (sv a (outsideZeros a ha)).trans (lk.env.clean a ha)
  have hdr : v.getReg .x6 = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 leaf 0 0 0 := by
    change s.getReg .x24 ||| 256#64 = _
    rw [lk.header]
    exact leafRepBase leaf hl
  have hout : ResponseAt v ans := houtFromHash call ans h12
  have rep := repRun (s := v) (kind := KIND_WOTS_LEAF) (i1 := leaf) (i2 := 0) (x := ans) rfl (Or.inl rfl)
    (by decide) rfl hdr lk.env.service lk.env.response hout
    (clean 0x31f8 (by decide)) (clean 0x3220 (by decide)) (clean 0x3228 (by decide))
  refine (Run.pre tail rep).weaken (by decide) (by decide) ?_
  rintro z y ⟨zpc, z14, z15, zregs, z11, zmem⟩
  have all : MemEqOutside scratch s z := sv.trans zmem
  have last : s.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex 0 leaf) := by
    simpa [lastLeafIndex] using lk.index
  refine ⟨?_, lk.env.keep ((zregs .x3 (by decide)).trans lk.env.gp.symm) (zregs .x5 (by decide))
      ((zregs .x12 (by decide)).trans lk.env.response) z11 all,
    (zregs .x2 (by decide)).trans lk.stack, (zregs .x18 (by decide)).trans lk.height,
    (zregs .x19 (by decide)).trans last, z14, fun _ => z15,
    z14.trans (merkleNodeOf_parts 1 y).1, fun a ha => all a (scratch_below sp hsp a ha), ?_⟩
  · rw [zpc]
    change s.getReg .x1 &&& ~~~1#64 = ret
    rw [lk.ret, pack_return ret retAl]
  · rw [zregs .x16 (by decide)]
    exact lk.a6

private theorem activeLeafHash {s : MachineState} {seed leaf sp ret ends}
    (lk : LeafFixed s seed leaf sp ret) (tab : EndTable s leaf ends) (len : ends.length = 22)
    (hl : leaf < 422) (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat)
    (pc : s.pc = 0x11e8) (src : s.getReg .x10 = 0x400#64) :
    Run s (Scheme.htLeafHashM 3 0 leaf ends) 70 1300
      (fun z r => TreePost s z seed 0 leaf sp ret r) := by
  have data (j : Nat) (hj : j < 46) : s.getMem (0x400+BitVec.ofNat 64 (16+8*j)) = nodesPayloadWord ends j := by
    by_cases h : j < 44
    · have ii : j / 2 < ends.length := by omega
      rw [endpointWord_of_lt j ii]
      have m := tab.words (j/2) ii
      change (s.getMem _, s.getMem _) = _ at m
      change s.getMem (BitVec.ofNat 64 0x400 + BitVec.ofNat 64 (16+8*j)) = _
      rw [bv_ofNat_add]
      by_cases even : j % 2 = 0
      · rw [if_pos even, show 0x400 + (16+8*j) = 0x410+16*(j/2) by omega]
        exact congrArg Prod.fst m
      · rw [if_neg even, show 0x400 + (16+8*j) = 0x418+16*(j/2) by omega]
        exact congrArg Prod.snd m
    · rw [endpointWord_of_le j (by omega)]
      have jv : j = 44 ∨ j = 45 := by omega
      rcases jv with rfl | rfl <;> exact lk.env.clean _ (by decide)
  exact leafHash lk (by omega) (by omega : ends.length ≤ 22) retAl spMin pc
    src tab.mask (lk.env.clean 0x408 (by decide)) data

private theorem leafRun {s : MachineState} {seed : BitVec 128} {b : Nat} {sp ret : Word}
    (env : Env s seed) (pc : s.pc = 0x10c0) (stack : s.getReg .x2 = sp)
    (height : s.getReg .x18 = 0#64) (index : s.getReg .x19 = BitVec.ofNat 64 b)
    (ra : s.getReg .x1 = ret) (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat)
    (act : b < 422) (a6 : s.getReg .x16 <<< 40 = 0#64) :
    Run s (leafM seed b) 32000 160000
      (fun z r => TreePost s z seed 0 b sp ret r) := by
  let t := leaf.res.toState s
  have pre : Steps image s 4 4 t := path_steps leaf trivial (gp_entry env pc)
  have fixed' : LeafFixed t seed b sp ret :=
    ⟨env.keep env.gp.symm rfl env.response env.requestLen (fun _ _ => rfl), stack, height, index, ra,
      by change (s.getReg .x19 <<< 16) ||| 0x3000#64 = _; rw [index, BitVec.or_comm (BitVec.ofNat 64 b <<< 16) 0x3000#64], a6⟩
  have mask : t.getReg .x25 = packedLeafHeader b [] := by
    change ((s.getReg .x19 <<< 16) ||| 0x3000#64) ||| 256#64 = _
    rw [index, BitVec.or_comm (BitVec.ofNat 64 b <<< 16) 0x3000#64]
    exact BitVec.or_comm _ _
  have tab : EndTable t b [] := ⟨rfl, mask, by simp⟩
  have hreassoc : leafM seed b =
      (do let p0 ← hQuery (wirePrfHt 3 0 b 0 seed)
          let p1 ← hQuery (wirePrfHt 3 0 b 1 seed)
          pure (p0, p1)) >>= (fun pr =>
        leafChainsM 3 0 b (pr.1.extractLsb' 0 128) (pr.1.extractLsb' 128 128)
          (pr.2.extractLsb' 0 128) (pr.2.extractLsb' 128 128) 42 none 0 22 [] [] >>=
        fun x => Scheme.htLeafHashM 3 0 b x.1) := by
    simp only [leafM, bind_assoc, pure_bind]
    try (apply bind_congr; intro p0; apply bind_congr; intro p1; apply bind_congr; rintro ⟨e, m⟩; rfl)
  rw [hreassoc]
  have prfs := prfPair fixed' tab rfl (by omega)
  refine (Run.pre pre (prfs.bind (k' := 1370 * 22 + 70) (c' := 6920 * 22 + 1300) fun u1 pr hpr => ?_)).weaken
    (by decide) (by decide) (fun _ _ h => h)
  obtain ⟨u1pc, u1f, u1t, u1c, u1m⟩ := hpr
  have chains := chainLoop seed b sp ret (pr.1.extractLsb' 0 128) (pr.1.extractLsb' 128 128)
    (pr.2.extractLsb' 0 128) (pr.2.extractLsb' 128 128) act 22 0 [] u1 (by decide) rfl u1pc
    (by intro h; omega) u1f u1t u1c
  refine chains.bind (k' := 70) (c' := 1300) fun u p hp => ?_
  rcases p with ⟨ends, saved⟩
  obtain ⟨upc, uf, ut, len, rfl, umem, usrc, _⟩ := hp
  have hash := activeLeafHash uf ut len act retAl spMin upc usrc
  refine hash.weaken le_rfl le_rfl ?_
  intro z r hz
  have hfr := u1m.trans umem
  exact { hz with frame := fun a ha => (hz.frame a ha).trans (hfr a (scratch_below sp spMin a ha)) }

private structure Stack (sp : Word) (h : Nat) : Prop where
  lower : 0x4000 + 64*h ≤ sp.toNat
  upper : sp.toNat ≤ MEMORY_BYTES
  aligned : sp.toNat % 64 = 0

private abbrev childStack (sp : Word) : Word := sp + (-64 : Word)

private theorem childStack_toNat {sp : Word} {h : Nat} (stk : Stack sp (h+1)) :
    (childStack sp).toNat = sp.toNat - 64 := by
  have repr : BitVec.ofNat 64 sp.toNat = sp := by simp
  change (sp + (-64 : Word)).toNat = _
  conv_lhs => rw [← repr]
  change (BitVec.ofNat 64 sp.toNat + BitVec.ofNat 64 (2^64-64)).toNat = _
  rw [bv_ofNat_add_neg_nat (k := 64) (by have := stk.lower; omega) sp.isLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem Stack.child {sp : Word} {h : Nat} (stk : Stack sp (h+1)) : Stack (childStack sp) h := by
  have he := childStack_toNat stk
  obtain ⟨lo, hi, al⟩ := stk
  exact ⟨by rw [he]; omega, by rw [he]; omega, by rw [he]; omega⟩

private theorem slotAccess {sp : Word} {h offset : Nat} (stk : Stack sp (h+1))
    (hoff : offset ≤ 56 ∧ offset % 8 = 0) :
    accessValid (childStack sp + BitVec.ofNat 64 offset) 8 = true := by
  have stkNat := childStack_toNat stk
  obtain ⟨lo, hi, al⟩ := stk
  have hoff' : offset < 64 := by omega
  have sz : MEMORY_BYTES = 16777216 := rfl
  have addr : (childStack sp + BitVec.ofNat 64 offset).toNat = sp.toNat - 64 + offset := by
    rw [BitVec.toNat_add, stkNat, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat _ 8 <;> rw [addr] <;> omega

private theorem slotNat {sp : Word} {h : Nat} (stk : Stack sp (h+1)) (n : Nat) (hn : n < 64) :
    (childStack sp + BitVec.ofNat 64 n).toNat = sp.toNat - 64 + n := by
  have hi := stk.upper
  have lo := stk.lower
  have sz : MEMORY_BYTES = 16777216 := rfl
  rw [BitVec.toNat_add, childStack_toNat stk, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem imm_32 (sp : Word) : childStack sp + 64#64 = sp := by
  simp [childStack, BitVec.add_assoc]

private theorem boundedChild {h b : Nat} (bound : (b+1) * 2^(h+1) ≤ 512) :
    ((2*b+1) * 2^h ≤ 512) ∧ ((2*b+1+1) * 2^h ≤ 512) := by
  have eq : (2*b+1+1)*2^h = (b+1)*2^(h+1) := by rw [Nat.pow_succ]; ring
  have each : (2*b+1+1)*2^h ≤ 512 := by rwa [eq]
  exact ⟨(Nat.mul_le_mul_right _ (by omega)).trans each, each⟩

private theorem nodeIndexBound (h b : Nat) (bound : (b+1)*2^h ≤ 512) : b < 512 := by
  have pos : 1 ≤ 2^h := Nat.one_le_pow _ _ (by decide)
  have le := Nat.mul_le_mul_left (b+1) pos
  simp only [Nat.mul_one] at le
  omega

private theorem leftIndex (h b : Nat) :
    firstLeafIndex (h+1) b = firstLeafIndex h (2*b) := by
  unfold firstLeafIndex
  rw [Nat.pow_succ]
  ring

private theorem rightIndex (h b : Nat) :
    BitVec.ofNat 64 (lastLeafIndex h (2*b)) + 1#64 =
      BitVec.ofNat 64 (firstLeafIndex h (2*b+1)) := by
  rw [bv_ofNat_add]
  congr 1
  unfold firstLeafIndex lastLeafIndex
  have pos : 0 < (2*b+1) * 2^h := Nat.mul_pos (by omega) (Nat.two_pow_pos h)
  omega

private theorem rightLastLeaf (h b : Nat) :
    lastLeafIndex h (2*b+1) = lastLeafIndex (h+1) b := by
  unfold lastLeafIndex
  rw [Nat.pow_succ]
  congr 1
  ring

private theorem parentIndex (h b : Nat) (bound : (b+1)*2^(h+1) ≤ 512) :
    BitVec.ofNat 64 (lastLeafIndex (h+1) b) >>> (h+1) = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 512 := nodeIndexBound (h+1) b bound
  have lastSmall : lastLeafIndex (h+1) b < 0x10000000 := by
    unfold lastLeafIndex
    omega
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_small lastSmall, bv_ofNat_toNat_small (by omega),
    Nat.shiftRight_eq_div_pow]
  let d := 2^(h+1)
  have pos : 0 < d := Nat.two_pow_pos _
  change ((b+1)*d-1) / d = b
  rw [show (b+1)*d-1 = d*b + (d-1) by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm b d]; omega,
    Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]

private theorem frameFromBeforePush {s t : MachineState} {sp : Word} {h : Nat}
    (stack : Stack sp (h+1))
    (eq : ∀ a, a ≠ childStack sp → t.getMem a = s.getMem a) :
    ∀ a, sp.toNat ≤ (a : Word).toNat → t.getMem a = s.getMem a := by
  intro a ha
  apply eq
  intro ha'
  rw [ha', childStack_toNat stack] at ha
  have := stack.lower
  omega

private theorem frameFromBeforePair {s t : MachineState} {sp : Word} {h : Nat}
    (stack : Stack sp (h+1))
    (eq : ∀ a, a ≠ childStack sp + 16 → a ≠ childStack sp + 24 → t.getMem a = s.getMem a) :
    ∀ a, sp.toNat ≤ (a : Word).toNat → t.getMem a = s.getMem a := by
  intro a ha
  have bounds := stack.lower
  have up := stack.upper
  have sz : MEMORY_BYTES = 16777216 := rfl
  have al (n : Nat) (hn : n ≤ 56) : (childStack sp + BitVec.ofNat 64 n).toNat = sp.toNat - 64 + n := by
    rw [BitVec.toNat_add, childStack_toNat stack, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  apply eq <;> intro ha'
  · rw [ha'] at ha
    change sp.toNat ≤ (childStack sp + BitVec.ofNat 64 16).toNat at ha
    rw [al 16 (by decide)] at ha
    omega
  · rw [ha'] at ha
    change sp.toNat ≤ (childStack sp + BitVec.ofNat 64 24).toNat at ha
    rw [al 24 (by decide)] at ha
    omega

private theorem childFrameWord {sp : Word} {h n : Nat} (stk : Stack sp (h+1)) (hn : n ≤ 56) :
    (childStack sp).toNat ≤ (childStack sp + BitVec.ofNat 64 n).toNat := by
  have hi := stk.upper
  have sz : MEMORY_BYTES = 16777216 := rfl
  rw [childStack_toNat stk, BitVec.toNat_add, childStack_toNat stk, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem treehashM_succ (seed : BitVec 128) (h b : Nat) :
    treehashM seed (h+1) b = if b * 2^(h+1) < 422 then
      (treehashM seed h (2*b) >>= fun left => treehashM seed h (2*b+1) >>= fun right =>
        Scheme.htNodeHashM 3 0 b h (merkleNodeOf (nodeE h) left) (merkleNodeOf (nodeE h) right))
    else Scheme.htPadSubtreeM seed 3 0 h b := rfl

private theorem padMask (k : Nat) (hk : k ≤ 8) :
    (0xffffffffffffffff#64 <<< k) ^^^ 0xffffffffffffffff#64 = BitVec.ofNat 64 (2^k - 1) := by
  interval_cases k <;> decide

private theorem padIndex (h b : Nat) (hh : h+1 ≤ 8) (bound : (b+1)*2^(h+1) ≤ 512) :
    BitVec.ofNat 64 (b * 2^(h+1)) ||| ((0xffffffffffffffff#64 <<< (h+1)) ^^^ 0xffffffffffffffff#64) =
      BitVec.ofNat 64 (lastLeafIndex (h+1) b) := by
  have pos : 1 ≤ 2^(h+1) := Nat.one_le_two_pow
  have b2 : b * 2^(h+1) + 2^(h+1) ≤ 512 := by rw [Nat.add_mul, Nat.one_mul] at bound; exact bound
  rw [padMask (h+1) hh, ← wordShl, BitVec.or_comm,
    bv_or_shift_eq_add (by omega) (by omega) (by omega)]
  unfold lastLeafIndex
  congr 1
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem padTestStep {s : MachineState} {n : Nat} (pc : s.pc = 0x1018)
    (idx : s.getReg .x19 = BitVec.ofNat 64 n) (hn : n < 0x10000000) :
    Steps image s 2 2 (padTest.res.toState s) ∧
      (padTest.res.toState s).pc = (if n < 422 then 0x1020 else 0x1084) := by
  refine ⟨block_steps padTest (atPC _ 6 rfl (by decide)) trivial (entry s pc), ?_⟩
  change (if (if BitVec.ult (s.getReg .x19) 422#64 then (1#64 : Word) else 0#64) == 0#64
    then (0x1084 : Word) else 0x1020) = _
  rw [idx, wordUlt hn (by decide)]
  by_cases h : n < 422 <;> simp [h] <;> decide

private structure MergeReady (s : MachineState) (seed : BitVec 128) (b h : Nat) (sp ret : Word)
    (L R : Node) (origin : MachineState) : Prop where
  env : Env s seed
  pc : s.pc = 0x104c
  spReg : s.getReg .x2 = childStack sp
  height : s.getReg .x18 = BitVec.ofNat 64 h
  index : s.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex (h+1) b)
  ra : s.getReg .x1 = ret
  w16 : s.getMem (childStack sp + 16) = nodeLo0 L
  w24 : s.getMem (childStack sp + 24) = nodeLo1 L
  w32 : s.getMem (childStack sp + 32) = nodeLo0 R
  w40 : s.getMem (childStack sp + 40) = nodeLo1 R
  earlier : ∀ a : Word, sp.toNat ≤ a.toNat → s.getMem a = origin.getMem a
  a6 : s.getReg .x16 <<< 40 = 0#64

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
private theorem mergeCore {s : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word} {L R : Node}
    {origin : MachineState} (mr : MergeReady s seed b h sp ret L R origin)
    (stk : Stack sp (h+1)) (retAl : ret.toNat % 4 = 0)
    (hh : h < 8) (retNZ : ret ≠ 0) (bound : (b+1)*2^(h+1) ≤ 512)
    (hL : nodeHiBit L = 0) (hR : nodeHiBit R = 0) :
    Run s (Scheme.htNodeHashM 3 0 b h L R) 60 600
      (fun z r => TreePost origin z seed (h+1) b sp ret r) := by
  obtain ⟨env, pc, spReg, height, index, ra, w16, w24, w32, w40, earlier, a6⟩ := mr
  have sl := stk.lower
  have sa := stk.aligned
  have su := stk.upper
  have sz : MEMORY_BYTES = 16777216 := rfl
  have spMin : 0x4000 ≤ sp.toNat := by omega
  have hb : b < 512 := nodeIndexBound (h+1) b bound
  let pre := merge.res.toState s
  let call := mergeBranch.res.toState pre
  have a0 := slotAccess stk (offset := 0) (by decide)
  rw [← spReg] at a0
  have obl : merge.res.obligs s := by
    first
      | exact a0
      | (change accessValid (s.getReg .x2 + BitVec.ofNat 64 0) 8 = true; exact a0)
      | (change accessValid (s.getReg .x2 + BitVec.ofNat 64 0) 8 = true ∧
            accessValid (s.getReg .x2 + BitVec.ofNat 64 0) 8 = true
         exact ⟨a0, a0⟩)
  have lead : Steps image s 10 10 call := (path_steps merge obl (gp_entry env pc)).trans
    (block_steps mergeBranch (atPC _ 28 rfl (by decide)) trivial (entry pre rfl))
  have hIdx : BinOp.eval .srl (s.getReg .x19) (s.getReg .x18 + 1#64) = BitVec.ofNat 64 b := by
    change s.getReg .x19 >>> ((s.getReg .x18 + 1#64).toNat % 64) = _
    rw [index, height, bv_ofNat_add, bv_ofNat_toNat_small (by omega),
      Nat.mod_eq_of_lt (by omega : h+1 < 64)]
    exact parentIndex h b bound
  have cw (a : Word) : call.getMem a =
      if a = childStack sp + BitVec.ofNat 64 0 then
        (((BinOp.eval .srl (s.getReg .x19) (s.getReg .x18 + 1#64)) <<< 16) ||| s.getReg .x12) |||
          (s.getReg .x18 <<< 28)
      else s.getMem a := by
    rw [← spReg]
    first
      | rfl
      | (change (if a = s.getReg .x2 then
            (((BinOp.eval .srl (s.getReg .x19) (s.getReg .x18 + 1#64)) <<< 16) ||| s.getReg .x12) |||
              (s.getReg .x18 <<< 28) else s.getMem a) = _
         rw [BitVec.add_zero])
  have slotNe (n m : Nat) (hn : n < 64) (hm : m < 64) (hnm : n ≠ m) :
      childStack sp + BitVec.ofNat 64 n ≠ childStack sp + BitVec.ofNat 64 m :=
    fun e => ofNat64_ne (by omega) (by omega) hnm ((BitVec.add_right_inj (childStack sp)).mp e)
  have cwOther (a : Word) (n0 : a ≠ childStack sp + BitVec.ofNat 64 0) :
      call.getMem a = s.getMem a := by
    rw [cw, if_neg n0]
  have m1 : FrameEq s call := by
    intro a _ hd
    apply cwOther; intro e; subst e; rw [slotNat stk _ (by decide)] at hd; omega
  have hiEq : ∀ a : Word, sp.toNat ≤ a.toNat → call.getMem a = s.getMem a := by
    intro a ha
    apply cwOther; intro e; subst e; rw [slotNat stk _ (by decide)] at ha; omega
  have h10 : call.getReg .x10 = childStack sp := by
    first
      | (change s.getReg .x2 + 0#64 = _; rw [BitVec.add_zero]; exact spReg)
      | (change s.getReg .x2 = _; exact spReg)
  have hal : (childStack sp).toNat % 8 = 0 := by rw [childStack_toNat stk]; omega
  have hfit : (childStack sp).toNat + 64 * 1 < 2 ^ 64 := by rw [childStack_toNat stk]; omega
  have hrng : (childStack sp).toNat + 64 * 1 ≤ MEMORY_BYTES := by rw [childStack_toNat stk]; omega
  have packet : hashInput call = wireH 3 0 b h L R := by
    rw [hashInput_of_memory call (childStack sp) 1 (by decide) h10 env.requestLen hal hfit]
    unfold wireH wireCircuit
    apply mkQuery_congr
    intro j hj
    interval_cases j
    · rw [cw, if_pos rfl]
      have maskZero : hiMaskOf [L, R] = 0 := by
        exact hiMaskOf_eq_zero _ (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      rw [hIdx, height, maskZero, env.response]
      exact mergeHdr b h hb (by omega)
    · rw [cw, if_neg (slotNe (8*1) 0 (by omega) (by omega) (by omega))]
      exact env.stk0 _ (by rw [slotNat stk _ (by omega)]; omega) (by rw [slotNat stk _ (by omega)]; omega)
    · rw [cw, if_neg (slotNe (8*2) 0 (by omega) (by omega) (by omega))]
      exact w16
    · rw [cw, if_neg (slotNe (8*3) 0 (by omega) (by omega) (by omega))]
      exact w24
    · rw [cw, if_neg (slotNe (8*4) 0 (by omega) (by omega) (by omega))]
      exact w32
    · rw [cw, if_neg (slotNe (8*5) 0 (by omega) (by omega) (by omega))]
      exact w40
    · rw [cw, if_neg (slotNe (8*6) 0 (by omega) (by omega) (by omega))]
      exact env.stk0 _ (by rw [slotNat stk _ (by omega)]; omega) (by rw [slotNat stk _ (by omega)]; omega)
    · rw [cw, if_neg (slotNe (8*7) 0 (by omega) (by omega) (by omega))]
      exact env.stk0 _ (by rw [slotNat stk _ (by omega)]; omega) (by rw [slotNat stk _ (by omega)]; omega)
  have valid := hashArgumentsValid_of call (childStack sp) 0x3200 1 h10 env.requestLen env.response
    (by decide) hal hrng (by decide) (by decide)
  have htSp : call.getReg .x2 = sp := by
    change s.getReg .x2 + 64#64 = sp
    rw [spReg, imm_32]
  have htH : call.getReg .x18 = BitVec.ofNat 64 (h+1) := by
    change s.getReg .x18 + 1#64 = _
    rw [height, bv_ofNat_add]
  have callPC : call.pc = 0x1074 := by
    change (if pre.getReg .x1 == 0#64 then (0x1250 : Word) else 0x1074) = _
    rw [show pre.getReg .x1 = ret from ra, beq_false_of_ne (a := ret) (b := 0#64) retNZ]; rfl
  have fetchCall : fetch image call = some (.base .ECALL) :=
    fetch_at_word (image := image) (idx := 29) rfl call callPC (by decide)
  have h8 : h < htHeight 3 - 1 := by
    have : htHeight 3 - 1 = 8 := by decide
    omega
  have eVal := Machine.RepSpecs.htNodeExtra_cases_lt (ly := 3) (k := h) h8
  simp only [Scheme.htNodeHashM, Scheme.repHashM]
  refine (Run.pre lead ((Run.hash fetchCall env.service valid packet).bind (k' := 43) (c' := 403)
    fun u x eq => ?_)).weaken (by decide) (by change 10 + (130 * 1 + 403) ≤ 600; decide) (fun _ _ hp => hp)
  subst u
  let t := writeHash call x
  have tpc : t.pc = 0x1078 := by rw [writeHash_pc, callPC]; rfl
  let v := mergeTail.res.toState t
  have tail : Steps image t 3 3 v := path_steps mergeTail trivial (entry t tpc)
  have t5 : v.getReg .x30 = BitVec.ofNat 64 (htNodeExtra 3 h) := by
    have key : ∀ k < 8, ((BitVec.ofNat 64 k + 1#64) + 9#64) >>> 3 = BitVec.ofNat 64 (htNodeExtra 3 k) := by
      decide
    have key2 : ∀ k < 8, (BitVec.ofNat 64 k + 10#64) >>> 3 = BitVec.ofNat 64 (htNodeExtra 3 k) := by
      decide
    first
      | (change ((s.getReg .x18 + 1#64) + 9#64) >>> 3 = _
         rw [height]; exact key h hh)
      | (change (s.getReg .x18 + 10#64) >>> 3 = _
         rw [height]; exact key2 h hh)
  have hdr : v.getReg .x6 = packHdr0 TAG_CIRCUIT KIND_H_HT 3 b h 0 0 := by
    change (((BinOp.eval .srl (s.getReg .x19) (s.getReg .x18 + 1#64)) <<< 16) ||| s.getReg .x12) |||
      (s.getReg .x18 <<< 28) = _
    rw [hIdx, height, env.response]
    exact mergeHdr b h hb (by omega)
  have hout : ResponseAt v x := houtFromHash call x env.response
  have mt : MemEqOutside scratch call t :=
    MemEqOutside.grow (hashFrame call x 0x3200 env.response (by decide)) (big := scratch) (by decide)
  have tv : MemEqOutside scratch t v := staticFrame mergeTail.res t scratch (by decide)
  have clean (a : Word) (ha : a ∈ zeros) : v.getMem a = 0#64 :=
    ((mt.trans tv) a (outsideZeros a ha)).trans
      ((m1 a (outsideZeros a ha) (Or.inl (zerosLow a ha))).trans (env.clean a ha))
  have rep := repRun (s := v) (kind := KIND_H_HT) (i1 := b) (i2 := h) (x := x) rfl eVal (by decide)
    t5 hdr env.service env.response hout
    (clean 0x31f8 (by decide)) (clean 0x3220 (by decide)) (clean 0x3228 (by decide))
  refine (Run.pre tail rep).weaken (by decide) (by decide) ?_
  rintro z y ⟨zpc, z14, z15, zregs, z11, zmem⟩
  have cz : MemEqOutside scratch call z := mt.trans (tv.trans zmem)
  have g3 : v.getReg .x3 = s.getReg .x3 := env.gp.symm
  refine ⟨?_, env.keepF ((zregs .x3 (by decide)).trans g3) (zregs .x5 (by decide))
      ((zregs .x12 (by decide)).trans env.response) z11 (m1.trans_mem cz),
    (zregs .x2 (by decide)).trans htSp, (zregs .x18 (by decide)).trans htH,
    (zregs .x19 (by decide)).trans index, z14, fun _ => z15, z14.trans (merkleNodeOf_parts _ y).1,
    fun a ha => ((cz a (scratch_below sp spMin a ha)).trans (hiEq a ha)).trans (earlier a ha), ?_⟩
  · rw [zpc]
    change s.getReg .x1 &&& ~~~1#64 = ret
    rw [ra, pack_return ret retAl]
  · rw [zregs .x16 (by decide)]
    exact a6

private def RootPost (z : MachineState) (r : BitVec 256) : Prop :=
  fetch image z = some (.base .ECALL) ∧ z.getReg .x5 = 1#64 ∧ z.getReg .x10 = 0#64 ∧
    z.getMem 32#64 = r.extractLsb' 0 64 ∧ z.getMem 40#64 = r.extractLsb' 64 64

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
private theorem mergeCoreRoot {s : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word} {L R : Node}
    {origin : MachineState} (mr : MergeReady s seed b h sp ret L R origin) (stk : Stack sp (h+1))
    (hh : h = 8) (retZ : ret = 0) (bound : (b+1)*2^(h+1) ≤ 512)
    (hL : nodeHiBit L = 0) (hR : nodeHiBit R = 0) :
    Run s (Scheme.htNodeHashM 3 0 b h L R) 60 600 (fun z r => RootPost z r) := by
  obtain ⟨env, pc, spReg, height, index, ra, w16, w24, w32, w40, -, -⟩ := mr
  have sl := stk.lower
  have sa := stk.aligned
  have su := stk.upper
  have sz : MEMORY_BYTES = 16777216 := rfl
  have hb : b < 512 := nodeIndexBound (h+1) b bound
  let pre := merge.res.toState s
  let call := mergeBranch.res.toState pre
  have a0 := slotAccess stk (offset := 0) (by decide)
  rw [← spReg] at a0
  have obl : merge.res.obligs s := by
    first
      | exact a0
      | (change accessValid (s.getReg .x2 + BitVec.ofNat 64 0) 8 = true; exact a0)
      | (change accessValid (s.getReg .x2 + BitVec.ofNat 64 0) 8 = true ∧
            accessValid (s.getReg .x2 + BitVec.ofNat 64 0) 8 = true
         exact ⟨a0, a0⟩)
  have lead : Steps image s 10 10 call := (path_steps merge obl (gp_entry env pc)).trans
    (block_steps mergeBranch (atPC _ 28 rfl (by decide)) trivial (entry pre rfl))
  have hIdx : BinOp.eval .srl (s.getReg .x19) (s.getReg .x18 + 1#64) = BitVec.ofNat 64 b := by
    change s.getReg .x19 >>> ((s.getReg .x18 + 1#64).toNat % 64) = _
    rw [index, height, bv_ofNat_add, bv_ofNat_toNat_small (by omega),
      Nat.mod_eq_of_lt (by omega : h+1 < 64)]
    exact parentIndex h b bound
  have cw (a : Word) : call.getMem a =
      if a = childStack sp + BitVec.ofNat 64 0 then
        (((BinOp.eval .srl (s.getReg .x19) (s.getReg .x18 + 1#64)) <<< 16) ||| s.getReg .x12) |||
          (s.getReg .x18 <<< 28)
      else s.getMem a := by
    rw [← spReg]
    first
      | rfl
      | (change (if a = s.getReg .x2 then
            (((BinOp.eval .srl (s.getReg .x19) (s.getReg .x18 + 1#64)) <<< 16) ||| s.getReg .x12) |||
              (s.getReg .x18 <<< 28) else s.getMem a) = _
         rw [BitVec.add_zero])
  have slotNe (n m : Nat) (hn : n < 64) (hm : m < 64) (hnm : n ≠ m) :
      childStack sp + BitVec.ofNat 64 n ≠ childStack sp + BitVec.ofNat 64 m :=
    fun e => ofNat64_ne (by omega) (by omega) hnm ((BitVec.add_right_inj (childStack sp)).mp e)
  have h10 : call.getReg .x10 = childStack sp := by
    first
      | (change s.getReg .x2 + 0#64 = _; rw [BitVec.add_zero]; exact spReg)
      | (change s.getReg .x2 = _; exact spReg)
  have hal : (childStack sp).toNat % 8 = 0 := by rw [childStack_toNat stk]; omega
  have hfit : (childStack sp).toNat + 64 * 1 < 2 ^ 64 := by rw [childStack_toNat stk]; omega
  have hrng : (childStack sp).toNat + 64 * 1 ≤ MEMORY_BYTES := by rw [childStack_toNat stk]; omega
  have callPC : call.pc = 0x1250 := by
    change (if pre.getReg .x1 == 0#64 then (0x1250 : Word) else 0x1074) = _
    rw [show pre.getReg .x1 = ret from ra, retZ]; rfl
  let c1 := rootReq.res.toState call
  have lead1 : Steps image call 1 1 c1 := path_steps rootReq trivial (entry call callPC)
  have fetch1 := path_ecall rootReq (s := call) trivial rfl
  have dst1 : c1.getReg .x12 = 32#64 := rfl
  have c1mem (a : Word) : c1.getMem a = call.getMem a :=
    staticFrame rootReq.res call [] (by decide) a (fun e he => by simp at he)
  have packet1 : hashInput c1 = wireH 3 0 b h L R := by
    rw [hashInput_of_memory c1 (childStack sp) 1 (by decide) h10 env.requestLen hal hfit]
    unfold wireH wireCircuit
    apply mkQuery_congr
    intro j hj
    interval_cases j
    · rw [c1mem, cw, if_pos rfl]
      have maskZero : hiMaskOf [L, R] = 0 := by
        exact hiMaskOf_eq_zero _ (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      rw [hIdx, height, maskZero, env.response]
      exact mergeHdr b h hb (by omega)
    · rw [c1mem, cw, if_neg (slotNe (8*1) 0 (by omega) (by omega) (by omega))]
      exact env.stk0 _ (by rw [slotNat stk _ (by omega)]; omega) (by rw [slotNat stk _ (by omega)]; omega)
    · rw [c1mem, cw, if_neg (slotNe (8*2) 0 (by omega) (by omega) (by omega))]
      exact w16
    · rw [c1mem, cw, if_neg (slotNe (8*3) 0 (by omega) (by omega) (by omega))]
      exact w24
    · rw [c1mem, cw, if_neg (slotNe (8*4) 0 (by omega) (by omega) (by omega))]
      exact w32
    · rw [c1mem, cw, if_neg (slotNe (8*5) 0 (by omega) (by omega) (by omega))]
      exact w40
    · rw [c1mem, cw, if_neg (slotNe (8*6) 0 (by omega) (by omega) (by omega))]
      exact env.stk0 _ (by rw [slotNat stk _ (by omega)]; omega) (by rw [slotNat stk _ (by omega)]; omega)
    · rw [c1mem, cw, if_neg (slotNe (8*7) 0 (by omega) (by omega) (by omega))]
      exact env.stk0 _ (by rw [slotNat stk _ (by omega)]; omega) (by rw [slotNat stk _ (by omega)]; omega)
  have valid1 := hashArgumentsValid_of c1 (childStack sp) 32 1 h10 env.requestLen dst1
    (by decide) hal hrng (by decide) (by decide)
  subst hh
  rw [Machine.RepSpecs.htNodeHashM_root, ← bind_pure (hQuery (wireH 3 0 b 8 L R))]
  refine (Run.pre (lead.trans lead1) ((Run.hash fetch1 env.service valid1 packet1).bind (k' := 3) (c' := 3)
    fun u ans eq => ?_)).weaken (by decide) (by change (10+1)+(130*1+3) ≤ 600; decide) (fun _ _ hp => hp)
  subst u
  let u := writeHash c1 ans
  let z := rootFin.res.toState u
  have fin : Steps image u 3 3 z := path_steps rootFin trivial (entry u (by rw [writeHash_pc]; rfl))
  refine (Run.done ans fin).weaken (by decide) (by decide) ?_
  rintro _ ans ⟨rfl, rfl⟩
  have hw := writeHash_getMem_words c1 ans
  rw [dst1, show (32#64 : Word) + 8#64 = 40#64 by decide] at hw
  have zf := staticFrame rootFin.res u [] (by decide)
  exact ⟨path_ecall rootFin trivial rfl, rfl, rfl, (zf 32#64 (fun e he => by simp at he)).trans hw.1,
    (zf 40#64 (fun e he => by simp at he)).trans hw.2.1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
private theorem padRun {s : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (hh : h+1 ≤ 8) (bound : (b+1)*2^(h+1) ≤ 512) (isPad : 422 ≤ b*2^(h+1))
    (stk : Stack sp (h+1)) (retAl : ret.toNat % 4 = 0) (retNZ : ret ≠ 0)
    (pc : s.pc = 0x1084) (spReg : s.getReg .x2 = sp) (height : s.getReg .x18 = BitVec.ofNat 64 (h+1))
    (idx : s.getReg .x19 = BitVec.ofNat 64 (b*2^(h+1))) (ra : s.getReg .x1 = ret)
    (a6 : s.getReg .x16 <<< 40 = 0#64) (env : Env s seed) :
    Run s (Scheme.htPadSubtreeM seed 3 0 h b) 80 800 (fun z r => TreePost s z seed (h+1) b sp ret r) := by
  have sl := stk.lower
  have sa := stk.aligned
  have su := stk.upper
  have sz : MEMORY_BYTES = 16777216 := rfl
  have spMin : 0x4000 ≤ sp.toNat := by omega
  have b2 : b * 2^(h+1) + 2^(h+1) ≤ 512 := by rw [Nat.add_mul, Nat.one_mul] at bound; exact bound
  have pos : 1 ≤ 2^(h+1) := Nat.one_le_two_pow
  have lfl : b * 2^(h+1) < 512 := by omega
  let call := pad.res.toState s
  have lead : Steps image s 7 7 call := path_steps pad trivial (gp_entry env pc)
  have fetch0 : fetch image call = some (.base .ECALL) := path_ecall pad (s := s) trivial rfl
  have q16 : (childStack sp + 16).toNat = sp.toNat - 64 + 16 := slotNat stk 16 (by decide)
  have dst : call.getReg .x12 = childStack sp + 16 := by
    first
      | (change s.getReg .x2 + 0xffffffffffffffd0#64 = _
         rw [spReg, show childStack sp + 16 = sp + ((-64 : Word) + 16) from BitVec.add_assoc _ _ _]
         congr 1)
      | (change s.getReg .x2 + (-64 : Word) + 16#64 = _
         rw [spReg])
  have dstN : call.getReg .x12 = BitVec.ofNat 64 (sp.toNat - 48) := by
    rw [dst]
    apply BitVec.eq_of_toNat_eq
    rw [q16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have len : call.getReg .x11 = 64#64 := env.requestLen
  have packet : hashInput call = wirePrfHt 3 0 (b * 2^(h+1)) 0 seed := by
    rw [hashInput_of_memory call 0 1 (by decide) rfl len (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr
    intro j hj
    have hh0 : call.getMem 0 = packHdr0 TAG_PRF 0 3 (b * 2^(h+1)) 0 0 0 := by
      change ((s.getReg .x19 <<< 16) ||| 0x3000#64) ||| 1#64 = _
      rw [idx, BitVec.or_comm (BitVec.ofNat 64 (b * 2^(h+1)) <<< 16) 0x3000#64]
      exact prfHdr0 _ lfl
    have zeroWord (j : Word) (hj : j ∈ zeros) (ne : j ≠ 0) : call.getMem j = 0#64 := by
      change (if j = 0 then _ else _) = _
      rw [if_neg ne]
      exact env.clean j hj
    interval_cases j
    · exact hh0
    · exact zeroWord _ (by decide) (by decide)
    · exact env.seed0
    · exact env.seed1
    · exact zeroWord _ (by decide) (by decide)
    · exact zeroWord _ (by decide) (by decide)
    · exact zeroWord _ (by decide) (by decide)
    · exact zeroWord _ (by decide) (by decide)
  have valid0 : hashArgumentsValid call = true :=
    hashArgumentsValid_of call 0 (childStack sp + 16) 1 rfl len dst (by decide) (by decide) (by decide)
      (by rw [q16]; omega) (by rw [q16]; omega)
  simp only [Scheme.htPadSubtreeM]
  refine (Run.pre lead ((Run.hash fetch0 env.service valid0 packet).bind (k' := 70) (c' := 660)
      fun u prf eq => ?_)).weaken (by decide) (by change 7 + (130 * 1 + 660) ≤ 800; decide) (fun _ _ hp => hp)
  subst u
  let u := writeHash call prf
  let v := padAfter.res.toState u
  have after : Steps image u 7 7 v :=
    path_steps padAfter trivial (pin_entry (entry u (by rw [writeHash_pc]; rfl)) rfl)
  have hu : MemEqOutside [(sp.toNat - 48, sp.toNat - 48 + 32)] call u :=
    hashFrame call prf (sp.toNat - 48) dstN (by omega)
  have hs0 : MemEqOutside [(0, 8)] s call := staticFrame pad.res s [(0, 8)] (by decide)
  have frameV : FrameEq s v := by
    intro a ho hd
    have h1 := hu a (by intro e he; simp at he; subst he; omega)
    have h2 := hs0 a (fun e he => by simp at he; subst he; exact ho (0, 8) (by decide))
    exact h1.trans h2
  have earlier (a : Word) (ha : sp.toNat ≤ a.toNat) : v.getMem a = s.getMem a := by
    have h1 := hu a (by intro e he; simp at he; subst he; omega)
    have h2 := hs0 a (fun e he => by simp at he; subst he; omega)
    exact h1.trans h2
  have venv : Env v seed :=
    env.keepF (show v.getReg .x3 = s.getReg .x3 from env.gp.symm) rfl rfl env.requestLen frameV
  have vsp : v.getReg .x2 = childStack sp := by
    change s.getReg .x2 + (-64 : Word) = _
    rw [spReg]
  have vH : v.getReg .x18 = BitVec.ofNat 64 h := by
    change s.getReg .x18 + 0xffffffffffffffff#64 = _
    rw [height, bv_ofNat_add_neg1 (n := h) (by omega)]
  have vIdx : v.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex (h+1) b) := by
    change s.getReg .x19 ||| ((0xffffffffffffffff#64 <<< ((s.getReg .x18).toNat % 64)) ^^^
      0xffffffffffffffff#64) = _
    rw [idx, height, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
    exact padIndex h b hh bound
  have hw := writeHash_getMem_words call prf
  rw [dst] at hw
  have e24 : childStack sp + 16 + 8#64 = childStack sp + 24 := by rw [BitVec.add_assoc]; rfl
  have e32 : childStack sp + 16 + 16#64 = childStack sp + 32 := by rw [BitVec.add_assoc]; rfl
  have e40 : childStack sp + 16 + 24#64 = childStack sp + 40 := by rw [BitVec.add_assoc]; rfl
  rw [e24, e32, e40] at hw
  have vu (a : Word) : v.getMem a = u.getMem a :=
    staticFrame padAfter.res u [] (by decide) a (fun e he => by simp at he)
  have w16 : v.getMem (childStack sp + 16) = nodeLo0 (seedNode (prf.extractLsb' 0 128)) :=
    (vu _).trans (hw.1.trans (nodeLo0_seedNode_lo prf).symm)
  have w24 : v.getMem (childStack sp + 24) = nodeLo1 (seedNode (prf.extractLsb' 0 128)) :=
    (vu _).trans (hw.2.1.trans (nodeLo1_seedNode_lo prf).symm)
  have w32 : v.getMem (childStack sp + 32) = nodeLo0 (seedNode (prf.extractLsb' 128 128)) :=
    (vu _).trans (hw.2.2.1.trans (nodeLo0_seedNode_hi prf).symm)
  have w40 : v.getMem (childStack sp + 40) = nodeLo1 (seedNode (prf.extractLsb' 128 128)) :=
    (vu _).trans (hw.2.2.2.trans (nodeLo1_seedNode_hi prf).symm)
  have mr : MergeReady v seed b h sp ret (seedNode (prf.extractLsb' 0 128)) (seedNode (prf.extractLsb' 128 128)) s :=
    ⟨venv, rfl, vsp, vH, vIdx, ra, w16, w24, w32, w40, earlier, a6⟩
  have core := mergeCore mr stk retAl (by omega) retNZ bound (nodeHiBit_seedNode _) (nodeHiBit_seedNode _)
  exact (Run.pre after core).weaken (by decide) (by decide) (fun _ _ hp => hp)

private def treeSteps : Nat → Nat
  | 0 => 32001
  | h + 1 => 2 * treeSteps h + 100
private def treeCycles : Nat → Nat
  | 0 => 160001
  | h + 1 => 2 * treeCycles h + 1000

private def TreeRunner (seed : BitVec 128) (h : Nat) : Prop :=
    ∀ b (s : MachineState) (sp ret : Word), h ≤ 8 → (b+1)*2^h ≤ 512 → (h = 0 → b < 422) → Stack sp h →
      ret.toNat % 4 = 0 → ret ≠ 0 → s.pc = 0x1014 → s.getReg .x2 = sp →
      s.getReg .x18 = BitVec.ofNat 64 h → s.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h b) →
      s.getReg .x1 = ret → s.getReg .x16 <<< 40 = 0#64 → Env s seed →
      Run s (treehashM seed h b) (treeSteps h) (treeCycles h)
        (fun z r => TreePost s z seed h b sp ret r)

private theorem treeRun_zero (seed : BitVec 128) : TreeRunner seed 0 := by
  unfold TreeRunner
  intro b s sp ret hh bound leafB stk retAl _ pc spReg height idx ra a6 env
  let t := treeBranch.res.toState s
  have p : Steps image s 1 1 t :=
    block_steps treeBranch (atPC _ 5 rfl (by decide)) trivial (entry s pc)
  have ht : t.pc = 0x10c0 := by
    change (if s.getReg .x18 == 0#64 then (0x10c0 : Word) else 0x1018) = _
    rw [height]; rfl
  have e : Env t seed := env.keep rfl rfl env.response env.requestLen (fun _ _ => rfl)
  have sub : Run t (leafM seed b) 32000 160000 (fun z r => TreePost t z seed 0 b sp ret r) :=
    leafRun e ht spReg height (by
      change s.getReg .x19 = BitVec.ofNat 64 b
      simpa [firstLeafIndex] using idx) ra retAl stk.lower (leafB rfl) a6
  show Run s (leafM seed b) _ _ _
  refine (Run.pre p sub).weaken (by decide) (by decide) ?_
  intro z r hp
  exact { hp with frame := fun a ha => hp.frame a ha }

private theorem enterLeft {s : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (hh : h+1 ≤ 9) (stk : Stack sp (h+1)) (pc : s.pc = 0x1014)
    (spReg : s.getReg .x2 = sp) (height : s.getReg .x18 = BitVec.ofNat 64 (h+1))
    (idx : s.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex (h+1) b)) (ra : s.getReg .x1 = ret) (env : Env s seed)
    (act : b * 2^(h+1) < 422) :
    ∃ l, Steps image s 7 7 l ∧ l.pc = 0x1014 ∧ l.getReg .x2 = childStack sp ∧
      l.getReg .x18 = BitVec.ofNat 64 h ∧ l.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2*b)) ∧
      l.getReg .x1 = 0x1030 ∧ Env l seed ∧ l.getMem (childStack sp) = ret ∧
      (∀ a : Word, a ≠ childStack sp → l.getMem a = s.getMem a) ∧ l.getReg .x16 = s.getReg .x16 := by
  let r := treeBranch.res.toState s
  have branch : Steps image s 1 1 r :=
    block_steps treeBranch (atPC _ 5 rfl (by decide)) trivial (entry s pc)
  have rpc : r.pc = 0x1018 := by
    change (if s.getReg .x18 == 0#64 then (0x10c0 : Word) else 0x1018) = _
    rw [height]
    simp only [beq_false_of_ne (ofNat64_ne (a := h+1) (b := 0) (by omega) (by decide) (by omega)),
      Bool.false_eq_true, if_false]
  obtain ⟨tstep, tpc⟩ := padTestStep (s := r) (n := firstLeafIndex (h+1) b) rpc idx
    (by unfold firstLeafIndex; omega)
  let q := padTest.res.toState r
  have qpc : q.pc = 0x1020 := by
    rw [tpc, if_pos (by unfold firstLeafIndex; exact act)]
  let l := left.res.toState q
  have lObl : left.res.obligs q := by
    change accessValid (s.getReg .x2 + (-64 : Word)) 8 = true
    rw [spReg]
    simpa only [BitVec.add_zero] using slotAccess stk (offset := 0) (by decide)
  have lPre : Steps image q 4 4 l := path_steps left lObl (entry _ qpc)
  have lWord (a : Word) : l.getMem a =
      if a = childStack sp then s.getReg .x1 else s.getMem a := by
    change (if a = s.getReg .x2 + (-64 : Word) then s.getReg .x1 else s.getMem a) = _
    rw [spReg]
  have lFrame : ∀ a, a ≠ childStack sp → l.getMem a = s.getMem a := by
    intro a ne
    rw [lWord, if_neg ne]
  have lSaved : l.getMem (childStack sp) = ret := by
    rw [lWord, if_pos rfl, ra]
  have lStack : l.getReg .x2 = childStack sp := by change s.getReg .x2 + (-64 : Word) = _; rw [spReg]
  have lH : l.getReg .x18 = BitVec.ofNat 64 h := by
    change s.getReg .x18 + 0xffffffffffffffff#64 = _
    rw [height, bv_ofNat_add_neg1 (n := h) (by omega)]
  have lIndex : l.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2*b)) := by
    change s.getReg .x19 = _
    rw [idx, leftIndex]
  have lEnv : Env l seed := by
    refine ⟨env.gp, env.service, env.response, env.requestLen, (lFrame _ ?_).trans env.seed0, (lFrame _ ?_).trans env.seed1, ?_, ?_⟩
    · intro e
      have low := stk.child.lower
      rw [← e] at low
      change 0x4000 + 64*h ≤ 16 at low
      omega
    · intro e
      have low := stk.child.lower
      rw [← e] at low
      change 0x4000 + 64*h ≤ 24 at low
      omega
    · intro a ha
      refine (lFrame _ ?_).trans (env.clean a ha)
      intro e
      have low := stk.child.lower
      rw [← e] at low
      have high : a.toNat < 0x4000 := zerosLow a ha
      omega
    · intro a h1 h2
      refine (lFrame _ ?_).trans (env.stk0 a h1 h2)
      intro e
      rw [e, childStack_toNat stk] at h2
      have := stk.aligned
      have := stk.lower
      omega
  exact ⟨l, (branch.trans tstep).trans lPre, rfl, lStack, lH, lIndex, rfl, lEnv, lSaved, lFrame, rfl⟩

private theorem enterRight {u : MachineState} {seed : BitVec 128} {b h : Nat} {sp : Word}
    (stk : Stack sp (h+1)) (pc : u.pc = 0x1030)
    (spReg : u.getReg .x2 = childStack sp) (height : u.getReg .x18 = BitVec.ofNat 64 h)
    (idx : u.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex h (2*b))) (env : Env u seed) :
    ∃ v, Steps image u 4 4 v ∧ v.pc = 0x1014 ∧ v.getReg .x2 = childStack sp ∧
      v.getReg .x18 = BitVec.ofNat 64 h ∧ v.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2*b+1)) ∧
      v.getReg .x1 = 0x1040 ∧ Env v seed ∧
      (∀ a : Word, v.getMem a =
        if a = childStack sp + 24 then u.getReg .x15 else if a = childStack sp + 16 then
          u.getReg .x14 else u.getMem a) ∧
      (∀ a : Word, a ≠ childStack sp + 16 → a ≠ childStack sp + 24 → v.getMem a = u.getMem a) ∧
      (∀ a : Word, sp.toNat ≤ a.toNat → v.getMem a = u.getMem a) ∧ v.getReg .x16 = u.getReg .x16 := by
  let v := right.res.toState u
  have n1624 : childStack sp + 16 ≠ childStack sp + 24 := fun e =>
    absurd ((BitVec.add_right_inj (childStack sp)).mp e) (by decide)
  have rObl : right.res.obligs u := by
    first
      | (change accessValid (u.getReg .x2 + 24) 8 = true ∧ accessValid (u.getReg .x2 + 16) 8 = true
         rw [spReg]
         exact ⟨slotAccess stk (offset := 24) (by decide), slotAccess stk (offset := 16) (by decide)⟩)
      | (change accessValid (u.getReg .x2 + 16) 8 = true ∧ accessValid (u.getReg .x2 + 24) 8 = true
         rw [spReg]
         exact ⟨slotAccess stk (offset := 16) (by decide), slotAccess stk (offset := 24) (by decide)⟩)
  have prep : Steps image u 4 4 v := path_steps right rObl (entry _ pc)
  have rWord (a : Word) : v.getMem a =
      if a = childStack sp + 24 then u.getReg .x15 else if a = childStack sp + 16 then
        u.getReg .x14 else u.getMem a := by
    first
      | (change (if a = u.getReg .x2 + 24 then u.getReg .x15 else if a = u.getReg .x2 + 16 then
          u.getReg .x14 else u.getMem a) = _
         rw [spReg])
      | (change (if a = u.getReg .x2 + 16 then u.getReg .x14 else if a = u.getReg .x2 + 24 then
          u.getReg .x15 else u.getMem a) = _
         rw [spReg]
         by_cases h2 : a = childStack sp + 16
         · subst h2
           simp only [eq_self_iff_true, if_true, if_neg n1624]
         · by_cases h1 : a = childStack sp + 24
           · simp only [if_pos h1, if_neg h2]
           · simp only [if_neg h1, if_neg h2])
  have rFrame (a : Word) (n₁ : a ≠ childStack sp + 16) (n₂ : a ≠ childStack sp + 24) :
      v.getMem a = u.getMem a := by
    rw [rWord, if_neg n₂, if_neg n₁]
  have rIndex : v.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2*b+1)) := by
    change u.getReg .x19 + 1#64 = _
    rw [idx, rightIndex]
  have frameV := frameFromBeforePair stk rFrame
  have rEnv : Env v seed := by
    have early (a : Word) (ha : a.toNat < 0x4000) : v.getMem a = u.getMem a := by
      apply rFrame <;> intro e
      · rw [e] at ha
        change (childStack sp + BitVec.ofNat 64 16).toNat < 0x4000 at ha
        have := childFrameWord stk (n := 16) (by decide)
        have := stk.child.lower
        omega
      · rw [e] at ha
        change (childStack sp + BitVec.ofNat 64 24).toNat < 0x4000 at ha
        have := childFrameWord stk (n := 24) (by decide)
        have := stk.child.lower
        omega
    refine ⟨env.gp, env.service, env.response, env.requestLen, (early _ (by decide)).trans env.seed0,
      (early _ (by decide)).trans env.seed1, fun a ha => (early _ (zerosLow a ha)).trans (env.clean a ha), ?_⟩
    intro a h1 h2
    have q16 : (childStack sp + 16).toNat = sp.toNat - 64 + 16 := slotNat stk 16 (by decide)
    have q24 : (childStack sp + 24).toNat = sp.toNat - 64 + 24 := slotNat stk 24 (by decide)
    have := stk.aligned
    have := stk.lower
    refine (rFrame a ?_ ?_).trans (env.stk0 a h1 h2) <;> intro e <;> rw [e] at h2 <;> omega
  exact ⟨v, prep, rfl, spReg, height, rIndex, rfl, rEnv, rWord, rFrame, frameV, rfl⟩

set_option maxRecDepth 8000 in
private theorem mergeEntry {s l u v w : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (hh : h < 9) (stk : Stack sp (h+1)) (rawL rawR : BitVec 256)
    (hp : TreePost l u seed h (2*b) (childStack sp) 0x1030 rawL)
    (hw : TreePost v w seed h (2*b+1) (childStack sp) 0x1040 rawR)
    (rWord : ∀ a : Word, v.getMem a =
        if a = childStack sp + 24 then u.getReg .x15 else if a = childStack sp + 16 then
          u.getReg .x14 else u.getMem a)
    (rFrame : ∀ a : Word, a ≠ childStack sp + 16 → a ≠ childStack sp + 24 → v.getMem a = u.getMem a)
    (frameV : ∀ a : Word, sp.toNat ≤ a.toNat → v.getMem a = u.getMem a)
    (lSaved : l.getMem (childStack sp) = ret)
    (lFrame : ∀ a : Word, a ≠ childStack sp → l.getMem a = s.getMem a) :
    ∃ m, Steps image w 3 3 m ∧
      MergeReady m seed b h sp ret (merkleNodeOf (nodeE h) rawL) (merkleNodeOf (nodeE h) rawR) s := by
  have sl := stk.lower
  have sa := stk.aligned
  have su := stk.upper
  have sz : MEMORY_BYTES = 16777216 := rfl
  let m := mergeIn.res.toState w
  have a0 := slotAccess stk (offset := 0) (by decide)
  have a32 := slotAccess stk (offset := 32) (by decide)
  have a40 := slotAccess stk (offset := 40) (by decide)
  rw [← hw.stack] at a0 a32 a40
  have obl : mergeIn.res.obligs w := by
    first
      | (change accessValid (w.getReg .x2 + BitVec.ofNat 64 40) 8 = true ∧
            accessValid (w.getReg .x2 + BitVec.ofNat 64 32) 8 = true ∧
            accessValid (w.getReg .x2 + BitVec.ofNat 64 0) 8 = true
         exact ⟨a40, a32, a0⟩)
      | (change accessValid (w.getReg .x2 + BitVec.ofNat 64 0) 8 = true ∧
            accessValid (w.getReg .x2 + BitVec.ofNat 64 32) 8 = true ∧
            accessValid (w.getReg .x2 + BitVec.ofNat 64 40) 8 = true
         exact ⟨a0, a32, a40⟩)
      | (change accessValid (w.getReg .x2 + BitVec.ofNat 64 40) 8 = true ∧
            accessValid (w.getReg .x2 + BitVec.ofNat 64 32) 8 = true ∧
            accessValid (w.getReg .x2) 8 = true
         exact ⟨a40, a32, by simpa only [BitVec.add_zero] using a0⟩)
  have steps : Steps image w 3 3 m := path_steps mergeIn obl (entry w hw.pc)
  have cw (a : Word) : m.getMem a =
      if a = childStack sp + BitVec.ofNat 64 40 then w.getReg .x15
      else if a = childStack sp + BitVec.ofNat 64 32 then w.getReg .x14
      else w.getMem a := by
    rw [← hw.stack]
    first | rfl | done
  have slotNe (n k : Nat) (hn : n < 64) (hk : k < 64) (hnk : n ≠ k) :
      childStack sp + BitVec.ofNat 64 n ≠ childStack sp + BitVec.ofNat 64 k :=
    fun e => ofNat64_ne (by omega) (by omega) hnk ((BitVec.add_right_inj (childStack sp)).mp e)
  have cwOther (a : Word) (n40 : a ≠ childStack sp + BitVec.ofNat 64 40)
      (n32 : a ≠ childStack sp + BitVec.ofNat 64 32) : m.getMem a = w.getMem a := by
    rw [cw, if_neg n40, if_neg n32]
  have m1 : FrameEq w m := by
    intro a _ hd
    apply cwOther <;> intro e <;> subst e <;> rw [slotNat stk _ (by decide)] at hd <;> omega
  have hiEq : ∀ a : Word, sp.toNat ≤ a.toNat → m.getMem a = w.getMem a := by
    intro a ha
    apply cwOther <;> intro e <;> subst e <;> rw [slotNat stk _ (by decide)] at ha <;> omega
  have keep0 : (childStack sp).toNat ≤ (childStack sp).toNat := le_rfl
  have keep16 : (childStack sp).toNat ≤ (childStack sp + 16).toNat :=
    childFrameWord stk (n := 16) (by decide)
  have keep24 : (childStack sp).toNat ≤ (childStack sp + 24).toNat :=
    childFrameWord stk (n := 24) (by decide)
  have z0 : childStack sp + BitVec.ofNat 64 0 = childStack sp := BitVec.add_zero _
  have ne0_16 : childStack sp ≠ childStack sp + 16 := fun e =>
    slotNe 0 16 (by decide) (by decide) (by decide) (by rw [z0]; exact e)
  have ne0_24 : childStack sp ≠ childStack sp + 24 := fun e =>
    slotNe 0 24 (by decide) (by decide) (by decide) (by rw [z0]; exact e)
  have ne16_24 : childStack sp + 16 ≠ childStack sp + 24 := fun e =>
    absurd ((BitVec.add_right_inj (childStack sp)).mp e) (by decide)
  have keepRA : w.getMem (childStack sp) = ret :=
    (hw.frame _ keep0).trans ((rFrame _ ne0_16 ne0_24).trans ((hp.frame _ keep0).trans lSaved))
  have ra : m.getReg .x1 = ret := by
    first
      | (change w.getMem (w.getReg .x2) = ret; rw [hw.stack]; exact keepRA)
      | (change w.getMem (w.getReg .x2 + 0#64) = ret; rw [hw.stack, BitVec.add_zero]; exact keepRA)
  have g16 : m.getMem (childStack sp + 16) = nodeLo0 (merkleNodeOf (nodeE h) rawL) := by
    show m.getMem (childStack sp + BitVec.ofNat 64 16) = _
    rw [cwOther _ (slotNe 16 40 (by decide) (by decide) (by decide))
      (slotNe 16 32 (by decide) (by decide) (by decide))]
    have read := rWord (childStack sp + 16)
    rw [if_neg ne16_24, if_pos rfl] at read
    exact (hw.frame _ keep16).trans (read.trans hp.lo)
  have g24 : m.getMem (childStack sp + 24) = nodeLo1 (merkleNodeOf (nodeE h) rawL) := by
    show m.getMem (childStack sp + BitVec.ofNat 64 24) = _
    rw [cwOther _ (slotNe 24 40 (by decide) (by decide) (by decide))
      (slotNe 24 32 (by decide) (by decide) (by decide))]
    have read := rWord (childStack sp + 24)
    rw [if_pos rfl] at read
    exact (hw.frame _ keep24).trans (read.trans (hp.hi hh))
  have g32 : m.getMem (childStack sp + 32) = nodeLo0 (merkleNodeOf (nodeE h) rawR) := by
    show m.getMem (childStack sp + BitVec.ofNat 64 32) = _
    rw [cw, if_neg (slotNe 32 40 (by decide) (by decide) (by decide)), if_pos rfl]
    exact hw.lo
  have g40 : m.getMem (childStack sp + 40) = nodeLo1 (merkleNodeOf (nodeE h) rawR) := by
    show m.getMem (childStack sp + BitVec.ofNat 64 40) = _
    rw [cw, if_pos rfl]
    exact hw.hi hh
  have earlier (x : Word) (hx : sp.toNat ≤ x.toNat) : m.getMem x = s.getMem x := by
    have lower : (childStack sp).toNat ≤ sp.toNat := by
      rw [childStack_toNat stk]
      exact Nat.sub_le _ _
    have hc := lower.trans hx
    exact (hiEq x hx).trans ((hw.frame x hc).trans ((frameV x hx).trans ((hp.frame x hc).trans
      (frameFromBeforePush (s := s) (t := l) stk lFrame x hx))))
  have env : Env m seed :=
    hw.env.keepF rfl rfl hw.env.response hw.env.requestLen m1
  refine ⟨m, steps, env, rfl, hw.stack, hw.height, ?_, ra, g16, g24, g32, g40, earlier, hw.a6⟩
  change w.getReg .x19 = _
  rw [hw.index, rightLastLeaf]

private theorem runRightSubtree {s l u : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    {Q : MachineState → BitVec 256 → Prop}
    (hh : h+1 ≤ 9) (bound : (b+1)*2^(h+1) ≤ 512) (stk : Stack sp (h+1))
    (hchild : h = 0 → 2*b+1 < 422)
    (ih : TreeRunner seed h) (rawL : BitVec 256)
    (hp : TreePost l u seed h (2*b) (childStack sp) 0x1030 rawL)
    (lSaved : l.getMem (childStack sp) = ret)
    (lFrame : ∀ a : Word, a ≠ childStack sp → l.getMem a = s.getMem a)
    (core : ∀ (m : MachineState) (rawR : BitVec 256),
      MergeReady m seed b h sp ret (merkleNodeOf (nodeE h) rawL) (merkleNodeOf (nodeE h) rawR) s →
      Run m (Scheme.htNodeHashM 3 0 b h (merkleNodeOf (nodeE h) rawL) (merkleNodeOf (nodeE h) rawR)) 60 600 Q) :
    Run u (treehashM seed h (2*b+1) >>= fun right =>
        Scheme.htNodeHashM 3 0 b h (merkleNodeOf (nodeE h) rawL) (merkleNodeOf (nodeE h) right))
      (4 + (treeSteps h + 63)) (4 + (treeCycles h + 603)) Q := by
  unfold TreeRunner at ih
  have cb := boundedChild bound
  obtain ⟨v, prep, vPC, vSP, vH, rIndex, vRA, rEnv, rWord, rFrame, frameV, v16⟩ :=
    enterRight stk hp.pc hp.stack hp.height hp.index hp.env
  have other := ih (2*b+1) v (childStack sp) 0x1040 (by omega) cb.2 hchild stk.child (by decide) (by decide)
    vPC vSP vH rIndex vRA (by rw [v16]; exact hp.a6) rEnv
  refine Run.pre prep (other.bind (k' := 63) (c' := 603) fun w rawR hw => ?_)
  obtain ⟨m, msteps, mr⟩ := mergeEntry (by omega) stk rawL rawR hp hw rWord rFrame frameV lSaved lFrame
  exact Run.pre msteps (core m rawR mr)

private theorem childLeaf (b h : Nat) (act : b * 2^(h+1) < 422) :
    (h = 0 → 2*b < 422) ∧ (h = 0 → 2*b+1 < 422) := by
  constructor <;> intro h0 <;> subst h0 <;> simp only [Nat.zero_add, Nat.pow_one] at act <;> omega

private theorem treeRun_succ (seed : BitVec 128) (h : Nat) (ih : TreeRunner seed h) :
    TreeRunner seed (h+1) := by
  unfold TreeRunner
  have subtree := ih
  unfold TreeRunner at subtree
  intro b s sp ret hh bound _ stk retAl retNZ pc spReg height idx ra a6 env
  rw [treehashM_succ]
  by_cases act : b * 2^(h+1) < 422
  · rw [if_pos act]
    obtain ⟨l, lPre, lPC, lSP, lH, lIndex, lRA, lEnv, lSaved, lFrame, l16⟩ :=
      enterLeft (by omega) stk pc spReg height idx ra env act
    have cb := boundedChild bound
    have cl := childLeaf b h act
    have first := subtree (2*b) l (childStack sp) 0x1030 (by omega) cb.1 cl.1 stk.child (by decide) (by decide)
      lPC lSP lH lIndex lRA (by rw [l16]; exact a6) lEnv
    refine (Run.pre lPre (first.bind (k' := 4 + (treeSteps h + 63)) (c' := 4 + (treeCycles h + 603))
      fun u rawL hp => ?_)).weaken (by simp only [treeSteps]; omega) (by simp only [treeCycles]; omega)
      (fun _ _ hz => hz)
    exact runRightSubtree (by omega) bound stk cl.2 ih rawL hp lSaved lFrame
      (fun m rawR mr => mergeCore mr stk retAl (by omega) retNZ bound (merkle_hi_zero _ _) (merkle_hi_zero _ _))
  · rw [if_neg act]
    let r := treeBranch.res.toState s
    have branch : Steps image s 1 1 r :=
      block_steps treeBranch (atPC _ 5 rfl (by decide)) trivial (entry s pc)
    have rpc : r.pc = 0x1018 := by
      change (if s.getReg .x18 == 0#64 then (0x10c0 : Word) else 0x1018) = _
      rw [height]
      simp only [beq_false_of_ne (ofNat64_ne (a := h+1) (b := 0) (by omega) (by decide) (by omega)),
        Bool.false_eq_true, if_false]
    have bound' : b * 2^(h+1) < 512 := by
      rw [Nat.add_mul, Nat.one_mul] at bound
      have : 1 ≤ 2^(h+1) := Nat.one_le_two_pow
      omega
    obtain ⟨tstep, tpc⟩ := padTestStep (s := r) (n := firstLeafIndex (h+1) b) rpc idx
      (by unfold firstLeafIndex; omega)
    let q := padTest.res.toState r
    have qpc : q.pc = 0x1084 := by
      rw [tpc, if_neg (by unfold firstLeafIndex; exact act)]
    have qenv : Env q seed := env.keep rfl rfl env.response env.requestLen (fun _ _ => rfl)
    have pad := padRun (s := q) (seed := seed) (b := b) (h := h) (sp := sp) (ret := ret) (by omega) bound
      (by omega) stk retAl retNZ qpc spReg height idx ra a6 qenv
    refine (Run.pre (branch.trans tstep) pad).weaken (by simp only [treeSteps]; omega)
      (by simp only [treeCycles]; omega) ?_
    intro z r hp
    exact { hp with frame := fun a ha => hp.frame a ha }

private theorem treeRunRoot (seed : BitVec 128) (s : MachineState) (sp : Word) (stk : Stack sp 9)
    (pc : s.pc = 0x1014) (spReg : s.getReg .x2 = sp) (height : s.getReg .x18 = BitVec.ofNat 64 9)
    (idx : s.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex 9 0)) (ra : s.getReg .x1 = 0#64)
    (a6 : s.getReg .x16 <<< 40 = 0#64) (env : Env s seed) :
    Run s (treehashM seed 9 0) (treeSteps 9) (treeCycles 9) (fun z r => RootPost z r) := by
  have ih : TreeRunner seed 8 := by
    refine treeRun_succ seed 7 ?_
    refine treeRun_succ seed 6 ?_
    refine treeRun_succ seed 5 ?_
    refine treeRun_succ seed 4 ?_
    refine treeRun_succ seed 3 ?_
    refine treeRun_succ seed 2 ?_
    refine treeRun_succ seed 1 ?_
    refine treeRun_succ seed 0 ?_
    exact treeRun_zero seed
  have subtree := ih
  unfold TreeRunner at subtree
  have act : 0 * 2^(8+1) < 422 := by decide
  rw [treehashM_succ, if_pos act]
  obtain ⟨l, lPre, lPC, lSP, lH, lIndex, lRA, lEnv, lSaved, lFrame, l16⟩ :=
    enterLeft (h := 8) (b := 0) (by decide) stk pc spReg height idx ra env act
  have cb := boundedChild (h := 8) (b := 0) (by decide)
  have first := subtree (2*0) l (childStack sp) 0x1030 (by decide) cb.1 (by decide) stk.child (by decide) (by decide)
    lPC lSP lH lIndex lRA (by rw [l16]; exact a6) lEnv
  refine (Run.pre lPre (first.bind (k' := 4 + (treeSteps 8 + 63)) (c' := 4 + (treeCycles 8 + 603))
    fun u rawL hp => ?_)).weaken (by simp only [treeSteps]; omega) (by simp only [treeCycles]; omega)
    (fun _ _ hz => hz)
  exact runRightSubtree (by decide) (by decide) stk (by decide) ih rawL hp lSaved lFrame
    (fun m rawR mr => mergeCoreRoot mr stk rfl rfl (by decide) (merkle_hi_zero _ _) (merkle_hi_zero _ _))

private theorem loadedZeroReg (sk : SecretKey) (r : Reg) (hr : Reg.x2 ≠ r) :
    (loaded sk).getReg r = 0#64 := by
  unfold loaded initialState inputBuffers
  simp only [List.foldl_cons, List.foldl_nil, MachineState.getReg_setReg_ne _ _ _ _ hr,
    MachineState.getReg_writeBytesAsWords]
  cases r <;> rfl

private theorem loadedZeroMem (sk : SecretKey) (a : Word) (ha : 32 ≤ a.toNat) :
    (loaded sk).getMem a = 0#64 := by
  unfold loaded initialState inputBuffers
  simp only [compactSubmission, compactImages, Machine.Images.submission,
    Machine.Images.m167Layout, Machine.Images.m167Layout, List.foldl_cons, List.foldl_nil,
    show compactImage.data = [] from rfl, MachineState.writeBytesAsWords, MachineState.getMem_setReg]
  change (Riscv.initialMachine.writeBytesAsWords 0 (bytes sk)).getMem a = 0#64
  have frame (j : Nat) (hj : 8*j < (bytes sk).length) : a ≠ (0 : Word) + BitVec.ofNat 64 (8*j) := by
    intro ne
    have size : (bytes sk).length = 32 := by simp [bytes]
    rw [size] at hj
    rw [ne] at ha
    change 32 ≤ (0#64 + BitVec.ofNat 64 (8*j)).toNat at ha
    rw [BitVec.zero_add, bv_ofNat_toNat_small (by omega)] at ha
    omega
  exact getMem_writeBytesAsWords_ne Riscv.initialMachine 0 (bytes sk) a frame

private theorem zeroAddrRange (a : Word) (ha : a ∈ zeros) :
    32 ≤ a.toNat ∨ a = 8 := by
  simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with ha | ⟨i, hi, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · left
    rw [bv_ofNat_toNat_small (by omega)]
    omega

theorem keygen_execSim (sk : SecretKey) :
    ExecSim
      (fun exec out blks _ =>
        exec.exit = .success ∧
        exec.cycles < CYCLE_LIMIT ∧
        exec.compressions = blks ∧
        out = some (readOutput m167Sizes Machine.Images.m167Layout .keygen exec.state))
      (Riscv.execute compactImage CYCLE_LIMIT (initialState compactSubmission .keygen sk))
      (keygenIdeal sk) := by
  let s := loaded sk
  let t := setup.res.toState s
  obtain ⟨pc, sp, sk0, sk1⟩ := compactInitial sk
  change s.pc = 0x1000 at pc
  change s.getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES at sp
  have pre : Steps image s 5 5 t := path_steps setup trivial (entry s pc)
  have env : Env t (skSeedOf sk) := by
    refine ⟨rfl, loadedZeroReg sk .x5 (by decide), rfl, rfl, sk0, sk1, ?_, ?_⟩
    swap
    · intro a h1 _
      have ne : a ≠ 8 := by
        intro eq
        rw [eq] at h1
        exact (by decide : ¬0x4000 ≤ (8 : Word).toNat) h1
      change (if a = 8 then 0 else s.getMem a) = _
      rw [if_neg ne]
      exact loadedZeroMem sk a (by omega)
    intro a ha
    rcases zeroAddrRange a ha with h | rfl
    · have ne : a ≠ 8 := by
        intro eq
        rw [eq] at h
        exact (by decide : ¬32 ≤ (8 : Word).toNat) h
      change (if a = 8 then 0 else s.getMem a) = _
      rw [if_neg ne]
      exact loadedZeroMem sk a h
    · rfl
  have stack : Stack (BitVec.ofNat 64 MEMORY_BYTES) 9 := ⟨by decide, by decide, by decide⟩
  have run := treeRunRoot (skSeedOf sk) t (BitVec.ofNat 64 MEMORY_BYTES) stack rfl sp rfl (by
      change (loaded sk).getReg .x19 = 0#64
      exact loadedZeroReg sk .x19 (by decide)) (by
      change (loaded sk).getReg .x1 = 0#64
      exact loadedZeroReg sk .x1 (by decide)) (by
      change (loaded sk).getReg .x16 <<< 40 = 0#64
      rw [loadedZeroReg sk .x16 (by decide)]; decide) env
  have hs : Run s (treehashM (skSeedOf sk) 9 0) (5 + treeSteps 9) (5 + treeCycles 9)
      (fun z r => RootPost z r) :=
    Run.pre pre run
  have assembled := hs.sim.map (fun r => some (pkRootOf r))
  have ideal : (fun r : BitVec 256 => some (pkRootOf r)) <$>
      treehashM (skSeedOf sk) 9 0 = keygenIdeal sk := by
    unfold keygenIdeal
    rw [map_eq_bind_pure_comp]
    congr 1
  rw [ideal] at assembled
  refine assembled.halt (fuel := CYCLE_LIMIT) (by decide) ?_
  rintro z out cost ⟨r, ⟨post, bound⟩, rfl⟩ _
  obtain ⟨hf, h5, h10, lo, hi⟩ := post
  refine ⟨hf, h5, ?_, ?_, rfl, ?_⟩
  · simp [h10]
  · have fit : 5 + treeCycles 9 + 1 < CYCLE_LIMIT := by decide
    show cost.cycles + 1 < CYCLE_LIMIT
    omega
  · simp only [readOutput, Machine.Images.m167Layout, readBuffer_pk_eq_pkRoot _ r lo hi]
theorem keygen_output (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (compactSubmission.run .keygen sk)).output =
      evalWithAnswerFn h (keygenIdeal sk) := by
  have hev := (keygen_execSim sk).eval h
  obtain ⟨hexit, _, _, hout⟩ := hev
  unfold Submission.run
  rw [show compactSubmission.image .keygen = compactImage from rfl, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  dsimp only
  rw [if_pos hexit, show compactSubmission.sizes = m167Sizes from rfl, show compactSubmission.layout = Machine.Images.m167Layout from rfl,
    ← hout]

theorem keygen_termination (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (compactSubmission.run .keygen sk)).cycles < CYCLE_LIMIT := by
  obtain ⟨_, hcyc, _, _⟩ := (keygen_execSim sk).eval h
  have himg : compactSubmission.image .keygen = compactImage := rfl
  rw [evalWithAnswerFn_run_keygen_cycles h compactSubmission sk, himg]
  exact hcyc

end ShrincsGolfCandidate.M167_2832.SmallKeygen
