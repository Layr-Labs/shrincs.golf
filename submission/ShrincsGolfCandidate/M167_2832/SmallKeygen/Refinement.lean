import ShrincsGolfCandidate.M167_2832.SmallKeygen.Support
import ShrincsGolfCandidate.M167_2832.Machine.PisStartsProof

namespace ShrincsGolfCandidate.M167_2832.SmallKeygen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832 ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Scheme


set_option maxRecDepth 8192
set_option maxHeartbeats 800000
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

private theorem atPC (pc : Word) (i : Nat) (h : pc.toNat = 0x1000 + 4 * i) (hi : i ≤ 187) :
    CodeAt image pc (compactCode.drop i) := by
  have len : compactCode.length = 188 := rfl
  change _ ∧ _ ∧ _ ∧ compactCode.drop i <+: compactCode.drop _
  rw [h, show (0x1000 + 4 * i - 0x1000) / 4 = i by omega]
  exact ⟨by omega, by omega, by rw [List.length_drop, len]; omega, List.prefix_rfl⟩

private def gp := pin SymState.init .x3 0x3000
private def response := pin SymState.init .x12 0x3200

shrincs_block setup := pathRun {} image 0x1028 20 0x1000 SymState.init
shrincs_block finish := pathRun {} image 0 12 0x1018 SymState.init
shrincs_block treeBranch := symRunAux {} (compactCode.drop 10) 0x1028 1 SymState.init
shrincs_block left := pathRun {} image 0x1028 8 0x102c SymState.init
shrincs_block right := pathRun {} image 0x1028 8 0x103c SymState.init
shrincs_block merge := pathRun {} image 0 32 0x104c gp
shrincs_block leaf := pathRun {} image 0x10a0 8 0x1090 gp
shrincs_block leafPre := pathRun {} image 0x10a4 4 0x10a0 SymState.init
shrincs_block leafCheck := symRunAux {} (compactCode.drop 41) 0x10a4 1 SymState.init
shrincs_block pisEnv := pathRun {} image PIS_PC 16 0x10a8 SymState.init
shrincs_block pisRestore := pathRun {} image 0x10e0 8 0x10d0 gp
shrincs_block seedLoad := pathRun {} image 0x125c 8 0x10e0 SymState.init
shrincs_block afterChain := symRunAux {} (compactCode.drop 59) 0x10ec 2 SymState.init
shrincs_block prf := pathRun {} image 0 16 0x10f8 gp
shrincs_block padJump := pathRun {} image 0x1254 4 0x1110 SymState.init
shrincs_block padTail := pathRun {} image 0x1228 8 0x1254 response
shrincs_block chain := pathRun {} image 0x1268 16 0x125c SymState.init
shrincs_block save := pathRun {} image 0x12ec 12 0x12c8 gp
shrincs_block compressFull := pathRun {} image 0 16 0x1228 (pin gp .x10 0x400)
shrincs_block compressPad := pathRun {} image 0 16 0x1228 (pin gp .x10 0x31f0)
shrincs_block pack := pathRun {} image 0x1250 16 0x1234 response
shrincs_block chainSetup := pathRun {} image 0x1278 16 0x1268 gp
shrincs_block chainRequest := pathRun {} image 0 16 0x1278 gp
shrincs_block chainReduce := pathRun {} image 0x12c4 16 0x1298 response
shrincs_block chainTest := symRunAux {} (compactCode.drop 177) 0x12c4 1 SymState.init

private theorem pack_return (pc : Word) (h : pc.toNat % 4 = 0) :
    pc &&& ~~~1#64 = pc := by
  simpa using bv_add_align4 pc h 0

private theorem ret_step (s : MachineState) (pc : s.pc = 0x1250) :
    Steps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf := fetch_at_word (image := image) (idx := 148) rfl s pc (by decide)
  refine Steps.step hf ?_ (Steps.refl _)
  change ordinaryStep s (.base (.JALR .x0 .x1 0#12)) = _
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg,
    show signExtend12 0#12 = 0#64 by decide]

private abbrev scratch : List (Nat × Nat) :=
  [(0x3000,0x3008),(0x3010,0x3020),(0x3200,0x3220),(0x400,0x408),(0x410,0x570),
   (0x3600,0x3608),(0x3610,0x3630),(0x31f0,0x31f8),(0,8),(0x1000,0x1060)]
private abbrev chainScratch : List (Nat × Nat) :=
  [(0x3000,0x3008),(0x3010,0x3020),(0x3200,0x3220)]
private abbrev prfScratch : List (Nat × Nat) := [(0,8),(0x3200,0x3220)]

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
private structure Env (s : MachineState) (seed : BitVec 128) : Prop where
  gp : s.getReg .x3 = 0x3000#64
  service : s.getReg .x5 = 0#64
  response : s.getReg .x12 = 0x3200#64
  requestLen : s.getReg .x11 = 64#64
  seed0 : s.getMem 16 = seed.extractLsb' 0 64
  seed1 : s.getMem 24 = seed.extractLsb' 64 64
  clean : ∀ a ∈ zeros, s.getMem a = 0#64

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
    fun a ha => (m a (outsideZeros a ha)).trans (env.clean a ha)⟩

private theorem gp_entry {s : MachineState} {seed : BitVec 128} {pc : Word}
    (env : Env s seed) (hp : s.pc = pc) : gp.toState s pc = s :=
  pin_entry (entry s hp) env.gp

private abbrev leafClob : List Reg :=
  [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,.x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31]

private abbrev pisEnvClob : List Reg := [.x1,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x21]

private theorem RegsPreserved.mono {L L' : List Reg} {s t : MachineState}
    (h : RegsPreserved L s t) (sub : ∀ r ∈ L, r ∈ L') : RegsPreserved L' s t :=
  fun r hr => h r (fun hL => hr (sub r hL))

private abbrev pisRanges : List (Nat × Nat) := [(0x1000,0x1060),(0x1400,0x1560)]

private theorem outsidePis (a : Word) (ha : a ∈ zeros) :
    ∀ e ∈ pisRanges, a.toNat < e.1 ∨ e.2 ≤ a.toNat := by
  simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with h | ⟨i, hi, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro e he
    rw [bv_ofNat_toNat_small (by omega)]
    simp only [pisRanges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> dsimp only <;> omega

private theorem Env.keepPis {s t : MachineState} {seed : BitVec 128} (env : Env s seed)
    (g : t.getReg .x3 = s.getReg .x3)
    (svc : t.getReg .x5 = s.getReg .x5)
    (dst : t.getReg .x12 = 0x3200#64) (len : t.getReg .x11 = 64#64)
    (m : MemEqOutside pisRanges s t) : Env t seed :=
  ⟨g.trans env.gp, svc.trans env.service, dst, len,
    (m 16 (by decide)).trans env.seed0, (m 24 (by decide)).trans env.seed1,
    fun a ha => (m a (outsidePis a ha)).trans (env.clean a ha)⟩

private abbrev StartsAt (s : MachineState) (p0 p1 : BitVec 256) : Prop :=
  Machine.PisStartsProof.PisStartsInMem s 0x1400 4 p0 p1 22

private theorem StartsAt.keep {s t : MachineState} {p0 p1 : BitVec 256} (h : StartsAt s p0 p1)
    (m : MemEqOutside scratch s t) : StartsAt t p0 p1 := by
  intro k hk
  have h16 : (2 : Nat) ^ 4 = 16 := by decide
  have hb : 0x1400 + k * 16 + 8 < 0x10000000 := by omega
  have hp := h k hk
  simp only [h16] at hp
  refine ⟨(m _ ?_).trans hp.1, (m _ ?_).trans hp.2⟩ <;>
    · intro e he
      rw [bv_ofNat_toNat_small (by omega)]
      simp only [scratch, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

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

private theorem prfHdr (leaf pair : Nat) (hl : leaf < 512) (hp : pair < 11) :
    ((BitVec.ofNat 64 (2 * pair) <<< 27) ||| leafHdr leaf) ||| 1#64 =
      packHdr0 TAG_PRF 0 3 leaf pair 0 0 := by
  have hs : BitVec.ofNat 64 (2 * pair) <<< 27 = BitVec.ofNat 64 pair <<< 28 := by
    rw [wordShl, wordShl, Nat.mul_comm 2 pair, Nat.mul_assoc]; rfl
  rw [hs, BitVec.or_comm _ (leafHdr leaf), BitVec.or_comm _ (1#64 : Word)]
  simpa only [leafHdr, BitVec.or_assoc, show (3#64 <<< 12 : Word) = 0x3000#64 by decide] using ShrincsGolfCandidate.M167_2832.Machine.MemPreds.packHdr0_prfHt 3 leaf pair (by decide) (by omega) (by omega)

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

private theorem merkle_hi_zero (a : BitVec 256) : nodeHiBit (merkleNodeOf a) = 0 := merkle_hiBit_zero (inMerkle_merkleNodeOf a)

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

private theorem pureReturn (s : MachineState) (raw : BitVec 256) (pc : s.pc = 0x1234)
    (dst : s.getReg .x12 = 0x3200#64) (hout : ResponseAt s raw) (div : s.getReg .x31 = 140#64) :
    let t := pack.res.toState s
    let u := t.setPC (t.getReg .x1 &&& ~~~1#64)
    Steps image s 8 11 u ∧
    u.getReg .x14 = nodeLo0 (merkleNodeOf raw) ∧ u.getReg .x15 = nodeLo1 (merkleNodeOf raw) ∧
    u.getReg .x14 = raw.extractLsb' 0 64 ∧ u.getReg .x28 = raw.extractLsb' 64 64 ∧ MemEqOutside scratch s u := by
  dsimp only
  have prep : Steps image s 7 10 (pack.res.toState s) :=
    path_steps pack trivial (pin_entry (entry s pc) dst)
  refine ⟨prep.trans (ret_step _ rfl), ?_, ?_, ?_, ?_, ?_⟩
  · exact hout.1.trans (merkleNodeOf_parts raw).1.symm
  · change replaceByte (s.getMem 0x3208) 7 ((rv64_remu (s.getMem 0x3210) (s.getReg .x31)).truncate 8) = _
    rw [packTopByte]
    change ((s.getMem 0x3208 <<< 8) >>> 8) ||| (rv64_remu (s.getMem 0x3210) (s.getReg .x31) <<< 56) = _
    rw [show s.getMem 0x3208 = _ from hout.2.1, show s.getMem 0x3210 = _ from hout.2.2.1, div]
    exact (merkleNodeOf_parts raw).2.1.symm
  · exact hout.1
  · exact hout.2.1
  · exact staticFrame pack.res s scratch (by decide)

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

private theorem LeafFixed.keep {s t : MachineState} {seed : BitVec 128} {leaf : Nat} {sp ret : Word}
    (h : LeafFixed s seed leaf sp ret)
    (regs : RegsPreserved [.x6,.x7,.x8,.x10,.x13,.x14,.x15,.x16,.x17,
      .x20,.x21,.x22,.x25,.x28,.x29,.x30,.x31] s t)
    (mem : MemEqOutside scratch s t) : LeafFixed t seed leaf sp ret :=
  ⟨h.env.keep (regs _ (by decide)) (regs _ (by decide))
    ((regs _ (by decide)).trans h.env.response) ((regs _ (by decide)).trans h.env.requestLen) mem,
    (regs _ (by decide)).trans h.stack, (regs _ (by decide)).trans h.height,
    (regs _ (by decide)).trans h.index, (regs _ (by decide)).trans h.ret,
    (regs _ (by decide)).trans h.header⟩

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
  rcases he with rfl | rfl <;> dsimp only <;> omega

private def PrfCall (s : MachineState) : MachineState := prf.res.toState s

private theorem PrfPrefix_steps {s : MachineState} {seed leaf pair sp ret}
    (fixedRegs : LeafFixed s seed leaf sp ret)
    (counter : s.getReg .x22 = BitVec.ofNat 64 (2 * pair)) (pc : s.pc = 0x10f8)
    (hl : leaf < 512) (hp : pair < 11) :
    let call := PrfCall s
    Steps image s 5 5 call ∧ fetch image call = some (.base .ECALL) ∧
    call.getReg .x5 = 0#64 ∧ hashArgumentsValid call = true ∧
    hashInput call = wirePrfHt 3 0 leaf pair seed ∧
    call.getReg .x12 = 0x3200#64 ∧ MemEqOutside [(0,8)] s call := by
  dsimp only
  let call := PrfCall s
  have pre : Steps image s 5 5 call := path_steps prf trivial (gp_entry fixedRegs.env pc)
  have frame := staticFrame prf.res s [(0,8)] (by decide)
  have dest : call.getReg .x12 = 0x3200#64 := fixedRegs.env.response
  have len : call.getReg .x11 = 64#64 := fixedRegs.env.requestLen
  have packet : hashInput call = wirePrfHt 3 0 leaf pair seed := by
    rw [hashInput_of_memory call 0 1 (by decide) rfl len (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr
    intro j hj
    have hh : call.getMem 0 = packHdr0 TAG_PRF 0 3 leaf pair 0 0 := by
      change ((s.getReg .x22 <<< 27) ||| s.getReg .x24) ||| 1#64 = _
      rw [counter, fixedRegs.header]
      exact prfHdr _ _ hl hp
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
  exact ⟨pre, path_ecall prf trivial rfl, fixedRegs.env.service,
    hashArgumentsValid_of call 0 0x3200 1 rfl len dest (by decide) (by decide) (by decide) (by decide) (by decide),
    packet, dest, frame⟩

private theorem leafChoose {s : MachineState} {leaf : Nat}
    (pc : s.pc = 0x10a4) (idx : s.getReg .x19 = BitVec.ofNat 64 leaf)
    (bound : s.getReg .x6 = 422#64) (hl : leaf < 512) :
    let t := leafCheck.res.toState s
    Steps image s 1 1 t ∧ t.pc = (if leaf < 422 then 0x10a8 else 0x10f8) := by
  dsimp only
  refine ⟨block_steps leafCheck (atPC _ 41 rfl (by decide)) trivial (entry s pc), ?_⟩
  change (if !(BitVec.ult (s.getReg .x19) (s.getReg .x6)) then 0x10f8 else 0x10a8) = _
  rw [idx, bound]
  rw [wordUlt (a := leaf) (b := 422) (by omega) (by decide)]
  by_cases h : leaf < 422 <;> simp [h]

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

-- Round zero uses divisor 155. All later rounds use 140.
private structure ChainReady (s : MachineState) (seed : BitVec 128)
    (leaf ci k : Nat) (nd : Node) (ret : Word) : Prop where
  env : Env s seed
  link : s.getReg .x8 = ret
  source : s.getReg .x10 = 0x3000#64
  lo : s.getReg .x14 = nodeLo0 nd
  hi : s.getReg .x15 = nodeLo1 nd
  bit : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)
  hdr : s.getReg .x28 = packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0
  step : s.getReg .x29 = BitVec.ofNat 64 k
  limit : s.getReg .x30 = 42#64
  divisor : s.getReg .x31 = if k = 0 then 155#64 else 140#64

private theorem fixedChainRet (s : MachineState) (pc : s.pc = 0x12ec) :
    Steps image s 1 1 (s.setPC (s.getReg .x8 &&& ~~~1#64)) := by
  have hf := fetch_at_word (image := image) (idx := 187) rfl s pc (by decide)
  refine Steps.step hf ?_ (Steps.refl _)
  change ordinaryStep s (.base (.JALR .x0 .x8 0#12)) = _
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg,
    show signExtend12 0#12 = 0#64 by decide]

private theorem fixedChainStep {s : MachineState} {seed leaf ci k nd ret}
    (pc : s.pc = 0x1278) (ok : ChainReady s seed leaf ci k nd ret)
    (hl : leaf < 422) (hc : ci < 22) (hk : k < 42) :
    Run s (hQuery (wireCircuit 1 (by decide) KIND_F_HT 3 0 leaf ci k [nd])) 20 152
      (fun t a => t.pc = (if k+1 = 42 then 0x12c8 else 0x1278) ∧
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
    · change ((s.getReg .x29 <<< 33) ||| s.getReg .x28) ||| (s.getReg .x16 <<< 40) = _
      rw [ok.step, ok.hdr, ok.bit, BitVec.or_comm _ (packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0)]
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
    block_steps chainTest (atPC _ 177 rfl (by decide)) trivial (entry v rfl)
  have ct : v.getReg .x29 = BitVec.ofNat 64 (k+1) := by
    change s.getReg .x29 + 1#64 = _
    rw [ok.step, bv_ofNat_add]
  have nextPC : t.pc = (if k+1 = 42 then 0x12c8 else 0x1278) := by
    change (if (v.getReg .x29 != v.getReg .x30) then 0x1278 else 0x12c8) = _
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
  refine (Run.done a (dec.trans br)).weaken le_rfl le_rfl ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨nextPC, ⟨env, ok.link, ok.source, value.1,
    value.2.1, value.2.2, ok.hdr, ct, ok.limit, (if_neg (show k+1 ≠ 0 by omega)).symm⟩, regs, mem⟩

private def ChainPost (s t : MachineState) (ret : Word) (e : Node) : Prop :=
  t.pc = ret ∧ (t.getReg .x14,t.getReg .x15) = nodeWords e ∧
    t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e) ∧
    RegsPreserved chainClob s t ∧ MemEqOutside chainScratch s t ∧ t.getReg .x31 = 140#64

private theorem fixedChainLoop (seed : BitVec 128) (leaf ci : Nat) (ret : Word)
    (hl : leaf < 422) (hc : ci < 22) :
    ∀ (n k : Nat) (nd : Node) (s : MachineState), k+n = 42 →
      s.pc = (if n = 0 then 0x12c8 else 0x1278) → ChainReady s seed leaf ci k nd ret →
      Run s (chainWireM KIND_F_HT 3 0 leaf ci 1 k n nd) (20*n+1) (152*n+1)
        (fun t e => ChainPost s t 0x12c8 e) := by
  intro n
  induction n with
  | zero =>
    intro k nd s total pc ok
    simp only [chainWireM]
    refine (Run.done nd (Steps.refl s)).weaken (by decide) (by decide) ?_
    rintro t e ⟨ht, he⟩
    subst t
    subst e
    have div : s.getReg .x31 = 140#64 :=
      ok.divisor.trans (if_neg (show k ≠ 0 by omega))
    exact ⟨pc,
      Prod.ext ok.lo ok.hi, ok.bit, fun _ _ => rfl, fun _ _ => rfl, div⟩
  | succ n ih =>
    intro k nd s total pc ok
    have hk : k < 42 := by omega
    simp only [chainWireM]
    refine ((fixedChainStep pc ok hl hc hk).bind (k' := 20*n+1) (c' := 152*n+1)
      (fun t a post => ?_)).weaken (by omega) (by omega) (fun _ _ h => h)
    obtain ⟨hpc, ready, regs, mem⟩ := post
    have remain : k+1+n = 42 := by omega
    have next : t.pc = (if n = 0 then 0x12c8 else 0x1278) := by
      simp only [hpc, show (k+1 = 42) ↔ (n = 0) by omega]
    exact (ih (k+1) (rcRed 1 k a) t remain next ready).weaken le_rfl le_rfl
      (fun _ _ h => by
        obtain ⟨pc, words, bit, preserved, frame, divisor⟩ := h
        exact ⟨pc, words, bit, regs.trans preserved (fun _ p => p) (fun _ p => p),
          mem.trans frame, divisor⟩)

private theorem runFixedChain {s : MachineState} {seed leaf ci ret}
    (pc : s.pc = 0x1268) (env : Env s seed) (hl : leaf < 422) (hc : ci < 22)
    (link : s.getReg .x8 = ret)
    (hdr : s.getReg .x28 = packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf ci 0 0) (nd : Node)
    (lo : s.getReg .x14 = nodeLo0 nd) (hi : s.getReg .x15 = nodeLo1 nd)
    (bit : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    Run s (chainM 3 0 leaf ci 0 42 nd) 1106 6650 (fun t e => ChainPost s t 0x12c8 e) := by
  let t := chainSetup.res.toState s
  have pre : Steps image s 4 4 t := path_steps chainSetup trivial (gp_entry env pc)
  have regs : RegsPreserved chainClob s t := by
    intro r hr
    cases r <;> first | rfl | exact env.gp.symm | (exfalso; exact hr (by decide))
  have ready : ChainReady t seed leaf ci 0 nd ret :=
    ⟨env.keep (regs _ (by decide)) (regs _ (by decide)) env.response env.requestLen (fun _ _ => rfl), link,
      rfl, lo, hi, bit, hdr, rfl, rfl, rfl⟩
  have run := fixedChainLoop seed leaf ci ret hl hc 42 0 nd t rfl rfl ready
  rw [chainWireM_F] at run
  exact (Run.pre pre run).weaken (by decide) (by decide) (fun _ _ h =>
    by
      obtain ⟨pc, words, bit, preserved, frame, divisor⟩ := h
      exact ⟨pc, words, bit, regs.trans preserved (fun _ p => p) (fun _ p => p), frame, divisor⟩)

private theorem runOneChain {s : MachineState} {seed leaf sp ret ends next}
    (lk : LeafFixed s seed leaf sp ret) (tab : EndTable s leaf ends)
    (pc : s.pc = 0x125c) (hl : leaf < 422) (hc : ends.length < 22) (w : BitVec 128)
    (link : s.getReg .x8 = next) (aligned : next.toNat % 4 = 0)
    (seedRegs : (s.getReg .x14,s.getReg .x15) = nodeWords (seedNode w)) :
    Run s (chainM 3 0 leaf ends.length 0 42 (seedNode w)) 1122 6671
      (fun t e => t.pc = next ∧ LeafFixed t seed leaf sp ret ∧ EndTable t leaf (ends ++ [e]) ∧
        t.getReg .x6 = 22#64 ∧ t.getReg .x20 = s.getReg .x20 ∧ t.getReg .x21 = s.getReg .x21 ∧
        MemEqOutside scratch s t ∧ t.getReg .x10 = 0x400#64 ∧ t.getReg .x31 = 140#64) := by
  let c := ends.length
  let call := chain.res.toState s
  have pre : Steps image s 3 3 call := path_steps chain trivial (entry s pc)
  have env : Env call seed := lk.env.keep rfl rfl lk.env.response lk.env.requestLen (fun _ _ => rfl)
  have header : call.getReg .x28 = packHdr0 TAG_CIRCUIT KIND_F_HT 3 leaf c 0 0 := by
    change (s.getReg .x22 <<< 28) ||| s.getReg .x24 = _
    rw [tab.index, lk.header]
    exact chainHdr leaf c (by omega) hc
  have fixedRun := runFixedChain (s := call) (ret := next) rfl env hl hc
    link header (seedNode w) (congrArg Prod.fst seedRegs) (congrArg Prod.snd seedRegs)
    (by rw [seed_hi]; rfl)
  have run : Run call (chainM 3 0 leaf c 0 42 (seedNode w)) 1106 6650
      (fun u e => u.pc = 0x12c8 ∧ (u.getReg .x14,u.getReg .x15) = nodeWords e ∧
        u.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e) ∧ RegsPreserved (.x17 :: chainClob) s u ∧
        MemEqOutside chainScratch s u ∧ u.getReg .x31 = 140#64) := by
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
  have linkAtReturn : t.getReg .x8 = next := (regs _ (by decide)).trans link
  refine (Run.done e (st.trans (fixedChainRet t rfl))).weaken le_rfl le_rfl ?_
  rintro z result ⟨rfl, eq⟩
  subst result
  refine ⟨?_, lk.keep savedRegs frame, table_append e oldTable hc ix mask write, rfl,
    show u.getReg .x20 = _ from regs _ (by decide),
    show u.getReg .x21 = _ from regs _ (by decide), frame, rfl, div⟩
  change t.getReg .x8 &&& ~~~1#64 = next
  rw [linkAtReturn, pack_return next aligned]

private theorem leafPre_step (s : MachineState) (pc : s.pc = 0x10a0) :
    let t := leafPre.res.toState s
    Steps image s 1 1 t ∧ t.pc = 0x10a4 ∧ t.getReg .x6 = 422#64 ∧
      RegsPreserved [.x6] s t ∧ MemEqOutside [] s t := by
  dsimp only
  exact ⟨path_steps leafPre trivial (entry s pc), rfl, rfl,
    SymState.regsPreserved rfl s _, fun _ _ => rfl⟩

private theorem pisEnv_steps {s : MachineState} {seed : BitVec 128} {leaf : Nat} {sp ret : Word}
    (lk : LeafFixed s seed leaf sp ret) (pc : s.pc = 0x10a8) :
    let t := pisEnv.res.toState s
    Steps image s 10 10 t ∧ t.pc = PIS_PC ∧
      t.getReg .x10 = 3#64 ∧ t.getReg .x11 = 0#64 ∧
      t.getReg .x12 = BitVec.ofNat 64 leaf ∧ t.getReg .x13 = 22#64 ∧
      t.getReg .x14 = 0x1400#64 ∧ t.getReg .x15 = 4#64 ∧
      t.getReg .x21 = 0x1400#64 ∧ t.getReg .x9 = ret ∧ t.getReg .x1 = 0x10d0#64 ∧
      RegsPreserved pisEnvClob s t ∧ MemEqOutside [] s t := by
  dsimp only
  refine ⟨path_steps pisEnv trivial (entry s pc), rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, rfl,
    SymState.regsPreserved rfl s _, fun _ _ => rfl⟩
  · change s.getReg .x19 = _
    exact lk.index
  · change s.getReg .x1 = _
    exact lk.ret

private theorem codeAt_pis : CodeAt image PIS_PC Machine.AutoLayout.CODE_pis_starts := by
  have heq : Machine.AutoLayout.CODE_pis_starts = (compactCode.drop 69).take 69 := by
    decide +kernel
  obtain ⟨h1, h2, h3, hp⟩ := atPC PIS_PC 69 rfl (by decide)
  rw [heq]
  refine ⟨h1, h2, ?_, List.take_prefix _ _⟩
  have hv : PIS_PC.toNat = 0x1114 := rfl
  have len : compactCode.length = 188 := rfl
  rw [List.length_take, List.length_drop, len, hv]
  omega

private theorem pisRestore_steps (s : MachineState)
    (g3 : s.getReg .x3 = 0x3000#64) (pc : s.pc = 0x10d0) :
    let t := pisRestore.res.toState s
    Steps image s 4 4 t ∧ t.pc = 0x10e0 ∧
      t.getReg .x1 = s.getReg .x9 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = 0x3200#64 ∧
      RegsPreserved [.x1,.x3,.x5,.x11,.x12] s t ∧ MemEqOutside [] s t := by
  dsimp only
  refine ⟨path_steps pisRestore trivial (pin_entry (entry s pc) g3), rfl, rfl, rfl, rfl, ?_,
    SymState.regsPreserved rfl s _, fun _ _ => rfl⟩
  change 0x3000#64 + 512#64 = _
  rfl

private theorem seedLoad_steps (s : MachineState) (c : Nat) (hc : c < 22)
    (pc : s.pc = 0x10e0) (cur : s.getReg .x21 = BitVec.ofNat 64 (0x1400+16*c)) :
    let t := seedLoad.res.toState s
    Steps image s 3 3 t ∧ t.pc = 0x125c ∧ t.getReg .x8 = 0x10ec#64 ∧
      t.getReg .x14 = s.getMem (BitVec.ofNat 64 (0x1400+16*c)) ∧
      t.getReg .x15 = s.getMem (BitVec.ofNat 64 (0x1400+16*c+8)) ∧
      RegsPreserved [.x8,.x14,.x15] s t ∧ MemEqOutside [] s t := by
  dsimp only
  have obl : seedLoad.res.obligs s := by
    change accessValid (s.getReg .x21 + 8#64) 8 = true ∧ accessValid (s.getReg .x21 + 0#64) 8 = true
    rw [cur, BitVec.add_zero, bv_ofNat_add]
    constructor <;> (apply accessValid_of_nat _ 8 <;> rw [bv_ofNat_toNat_small (by omega)] <;>
      have hm : MEMORY_BYTES = 16777216 := rfl <;> omega)
  refine ⟨path_steps seedLoad obl (entry s pc), rfl, rfl, ?_, ?_,
    SymState.regsPreserved rfl s _, fun _ _ => rfl⟩
  · simp only [Result.toState_getReg, seedLoad.res, RegFile.get, E.eval, Addr.eval,
      BinOp.eval, LoadKind.read, memEval, cur, BitVec.add_zero]
  · simp only [Result.toState_getReg, seedLoad.res, RegFile.get, E.eval, Addr.eval,
      BinOp.eval, LoadKind.read, memEval, cur, bv_ofNat_add]

private theorem afterChain_step {s : MachineState} {seed : BitVec 128} {leaf : Nat} {sp ret : Word}
    {ends : List Node}
    (lk : LeafFixed s seed leaf sp ret) (tab : EndTable s leaf ends)
    (pc : s.pc = 0x10ec) (limit : s.getReg .x6 = 22#64) (c : ends.length ≤ 22) :
    let t := afterChain.res.toState s
    Steps image s 2 2 t ∧ t.pc = (if ends.length = 22 then 0x10f4 else 0x10e0) ∧
      t.getReg .x21 = s.getReg .x21 + 16#64 ∧ LeafFixed t seed leaf sp ret ∧ EndTable t leaf ends ∧
      RegsPreserved [.x21] s t ∧ MemEqOutside [] s t ∧
      t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x31 = s.getReg .x31 := by
  dsimp only
  let t := afterChain.res.toState s
  have step : Steps image s 2 2 t :=
    block_steps afterChain (atPC _ 59 rfl (by decide)) trivial (entry s pc)
  have next : t.pc = (if ends.length = 22 then 0x10f4 else 0x10e0) := by
    change (if s.getReg .x22 != s.getReg .x6 then (0x10e0 : Word) else 0x10f4) = _
    rw [tab.index, limit]
    by_cases h : ends.length = 22
    · simp [h]
    · have ne := ofNat64_ne (a := ends.length) (b := 22) (by omega) (by decide) h
      simp only [bne_iff_ne.mpr ne, if_true, if_neg h]
  have regs : RegsPreserved [.x21] s t := SymState.regsPreserved rfl s _
  exact ⟨step, next, rfl, lk.keep (regs.mono (by decide)) (fun _ _ => rfl),
    tab.keep c (regs _ (by decide)) (regs _ (by decide)) (fun _ _ _ => rfl), regs, fun _ _ => rfl,
    regs _ (by decide), regs _ (by decide)⟩

private theorem exit_step (s : MachineState) (pc : s.pc = 0x10f4) :
    Steps image s 1 1 (s.setPC 0x1228) := by
  have hf := fetch_at_word (image := image) (idx := 61) rfl s pc (by decide)
  refine Steps.step hf ?_ (Steps.refl _)
  change ordinaryStep s (.base (.JAL .x0 0x134#21)) = _
  simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg,
    show signExtend21 0x134#21 = 0x134#64 by decide]
  rw [pc]
  congr 1

private theorem chainLoop (seed : BitVec 128) (leaf : Nat) (sp ret : Word)
    (hl : leaf < 422) (p0 p1 : BitVec 256) :
    ∀ rem c (ends : List Node) (s : MachineState), c + rem = 22 → ends.length = c →
      s.pc = (if rem = 0 then 0x1228 else 0x10e0) →
      (rem = 0 → s.getReg .x10 = 0x400#64 ∧ s.getReg .x31 = 140#64) →
      (rem ≠ 0 → s.getReg .x21 = BitVec.ofNat 64 (0x1400+16*c)) →
      LeafFixed s seed leaf sp ret → EndTable s leaf ends → StartsAt s p0 p1 →
      Run s (Scheme.htLeafChainsM 3 0 leaf (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
              (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) none rem c ends.reverse [])
        (1130*rem) (6700*rem)
        (fun t res => t.pc = 0x1228 ∧ LeafFixed t seed leaf sp ret ∧ EndTable t leaf res.1 ∧
          res.1.length = 22 ∧ res.2 = [] ∧ MemEqOutside scratch s t ∧
          t.getReg .x10 = 0x400#64 ∧ t.getReg .x31 = 140#64) := by
  intro rem
  induction rem with
  | zero =>
    intro c ends s hcr hlen hpc src cur lk tab pis
    rw [if_pos rfl] at hpc
    simp only [Scheme.htLeafChainsM, List.reverse_reverse, List.reverse_nil]
    refine (Run.done (ends, []) (Steps.refl s)).weaken (by decide) (by decide) ?_
    rintro t result ⟨heq, ansEq⟩
    subst t
    subst result
    exact ⟨hpc, lk, tab, by change ends.length = 22; omega, rfl, MemEqOutside.refl _ s, src rfl⟩
  | succ rem ih =>
    intro c ends s hcr hlen hpc src cur lk tab pis
    have hc : c < 22 := by omega
    rw [if_neg (by omega : rem + 1 ≠ 0)] at hpc
    have cursor := cur (by omega)
    obtain ⟨lpre, lpc, link, lo, hi, lregs, lmem⟩ := seedLoad_steps s c hc hpc cursor
    let s1 := seedLoad.res.toState s
    have lk1 : LeafFixed s1 seed leaf sp ret :=
      lk.keep (lregs.mono (by decide)) (MemEqOutside.grow lmem (by decide))
    have tab1 : EndTable s1 leaf ends :=
      tab.keep (by omega) (lregs _ (by decide)) (lregs _ (by decide)) (fun _ _ _ => rfl)
    have pis1s : StartsAt s1 p0 p1 := StartsAt.keep pis (MemEqOutside.grow lmem (by decide))
    have h16 : (2 : Nat) ^ 4 = 16 := by decide
    have seedMem := pis c hc
    simp only [h16, Nat.mul_comm c 16] at seedMem
    have seedRegs : (s1.getReg .x14, s1.getReg .x15) = nodeWords (seedNode (pisStartOf p0 p1 c)) :=
      Prod.ext (lo.trans seedMem.1) (hi.trans seedMem.2)
    have one := runOneChain lk1 tab1 lpc hl (by rw [hlen]; omega) (pisStartOf p0 p1 c)
      link (by decide) seedRegs
    rw [hlen] at one
    have unfold1 : Scheme.htLeafOneChainM 3 0 leaf c none (seedNode (pisStart
        (p0.extractLsb' 0 128) (p0.extractLsb' 128 128) (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) c)) =
        (chainM 3 0 leaf c 0 42 (seedNode (pisStartOf p0 p1 c)) >>= fun e => pure (e, none)) := by
      simp only [Scheme.htLeafOneChainM, show htW 3 - 1 = 42 from rfl, pisStartOf]
    simp only [Scheme.htLeafChainsM, unfold1, bind_assoc, pure_bind]
    refine (Run.pre lpre (one.bind (k' := 1130*rem + 5) (c' := 6700*rem + 26)
      fun b e hb => ?_)).weaken (by omega) (by omega) (fun _ _ h => h)
    obtain ⟨bpc, blk, btab, blim, _, bx21, bmem, bsrc, bdiv⟩ := hb
    have bcur : b.getReg .x21 = BitVec.ofNat 64 (0x1400+16*c) := bx21.trans cursor
    obtain ⟨ap, apc, acur, alk, atab, aregs, amem, asrc, adiv⟩ :=
      afterChain_step blk btab bpc blim
        (by simp only [List.length_append, List.length_singleton]; omega)
    let ends1 := ends ++ [e]
    have len1 : ends1.length = c + 1 := by simp [ends1, hlen]
    have pis1 : StartsAt _ p0 p1 := StartsAt.keep pis1s bmem
    have pis2 : StartsAt _ p0 p1 := StartsAt.keep pis1 (MemEqOutside.grow amem (by decide))
    have cur1 : BitVec.ofNat 64 (0x1400 + 16 * (c + 1)) =
        (BitVec.ofNat 64 (0x1400+16*c)) + 16#64 := by
      rw [show (0x1400 + 16 * (c + 1)) = (0x1400 + 16 * c) + 16 by omega, bv_ofNat_add] <;> omega
    by_cases last : rem = 0
    · subst last
      have c22 : c + 1 = 22 := by omega
      have apc' : (afterChain.res.toState b).pc = 0x10f4 := by
        rw [apc, if_pos (by simp only [ends1, List.length_append, List.length_singleton]; omega)]
      have ex := exit_step (afterChain.res.toState b) apc'
      have alk' : LeafFixed ((afterChain.res.toState b).setPC 0x1228) seed leaf sp ret :=
        alk.keep (fun _ _ => rfl) (fun _ _ => rfl)
      have atab' : EndTable ((afterChain.res.toState b).setPC 0x1228) leaf ends1 :=
        atab.keep (by rw [len1]; omega) rfl rfl (fun _ _ _ => rfl)
      have after := ih (c+1) ends1 ((afterChain.res.toState b).setPC 0x1228)
        (by omega) len1 (by rw [if_pos rfl]; rfl) (fun _ => ⟨asrc.trans bsrc, adiv.trans bdiv⟩)
        (fun h => absurd h (by decide)) alk' atab' pis2
      simp only [ends1, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.singleton_append] at after
      refine (after.pre (ap.trans ex)).weaken (by omega) (by omega) ?_
      intro z result hz
      obtain ⟨zpc, zfixed, ztable, zlen, zsaved, zframe, zsrc, zdiv⟩ := hz
      exact ⟨zpc, zfixed, ztable, zlen, zsaved,
        (MemEqOutside.grow lmem (by decide)).trans (bmem.trans
          ((MemEqOutside.grow amem (by decide)).trans zframe)), zsrc, zdiv⟩
    · have apc' : (afterChain.res.toState b).pc = 0x10e0 := by
        rw [apc, if_neg (by simp only [ends1, List.length_append, List.length_singleton]; omega)]
      have after := ih (c+1) ends1 (afterChain.res.toState b)
        (by omega) len1 (by rw [if_neg last]; exact apc') (fun h => absurd h last)
        (fun _ => by rw [acur, bcur, cur1]) alk atab pis2
      simp only [ends1, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.singleton_append] at after
      refine (after.pre ap).weaken (by omega) (by omega) ?_
      intro z result hz
      obtain ⟨zpc, zfixed, ztable, zlen, zsaved, zframe, zsrc, zdiv⟩ := hz
      exact ⟨zpc, zfixed, ztable, zlen, zsaved,
        (MemEqOutside.grow lmem (by decide)).trans (bmem.trans
          ((MemEqOutside.grow amem (by decide)).trans zframe)), zsrc, zdiv⟩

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
  lo : t.getReg .x14 = nodeLo0 (merkleNodeOf raw)
  hi : t.getReg .x15 = nodeLo1 (merkleNodeOf raw)
  raw0 : t.getReg .x14 = raw.extractLsb' 0 64
  raw1 : t.getReg .x28 = raw.extractLsb' 64 64
  divisor : t.getReg .x31 = 140#64
  frame : ∀ a : Word, sp.toNat ≤ a.toNat → t.getMem a = s.getMem a

private theorem scratch_below (sp : Word) (hsp : 0x4000 ≤ sp.toNat) (a : Word) (ha : sp.toNat ≤ a.toNat) :
    ∀ e ∈ scratch, a.toNat < e.1 ∨ e.2 ≤ a.toNat := by
  intro e he
  have bound : ∀ e ∈ scratch, e.2 ≤ 0x4000 := by decide
  exact Or.inr ((bound e he).trans (hsp.trans ha))

private theorem leafFinish {s t : MachineState} {seed leaf sp ret}
    (lk : LeafFixed s seed leaf sp ret) (retAl : ret.toNat % 4 = 0)
    (hsp : 0x4000 ≤ sp.toNat) (hp : t.pc = 0x1234)
    (dst : t.getReg .x12 = 0x3200#64) (raw : BitVec 256) (hout : ResponseAt t raw)
    (div : t.getReg .x31 = 140#64)
    (mem : MemEqOutside scratch s t)
    (g : t.getReg .x3 = s.getReg .x3)
    (svc : t.getReg .x5 = s.getReg .x5)
    (st : t.getReg .x2 = s.getReg .x2) (height : t.getReg .x18 = s.getReg .x18)
    (index : t.getReg .x19 = s.getReg .x19) (link : t.getReg .x1 = s.getReg .x1) :
    Run t (pure (raw, ([] : List Node))) 11 14 (fun u r => TreePost s u seed 0 leaf sp ret r.1 ∧ r.2 = []) := by
  obtain ⟨step, lo, hi, raw0, raw1, frame⟩ := pureReturn t raw hp dst hout div
  have finished := mem.trans frame
  refine (Run.done (raw, []) step).weaken (by decide) (by decide) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have last : t.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex 0 leaf) := by
    simpa [lastLeafIndex] using index.trans lk.index
  refine ⟨⟨?_, lk.env.keep g svc rfl rfl finished, st.trans lk.stack, height.trans lk.height,
      last, lo, hi, raw0, raw1, div, fun a ha => finished a (scratch_below sp hsp a ha)⟩, rfl⟩
  change t.getReg .x1 &&& ~~~1#64 = ret
  rw [link, lk.ret, pack_return ret retAl]

private theorem endpointWord_of_lt {ends : List Node} (j : Nat) (h : j / 2 < ends.length) :
    nodesPayloadWord ends j =
      if j % 2 = 0 then nodeLo0 (ends.getD (j / 2) 0) else nodeLo1 (ends.getD (j / 2) 0) := by
  simp [nodesPayloadWord, List.getD_eq_getElem?_getD, h]

private theorem endpointWord_of_le {ends : List Node} (j : Nat) (h : ends.length ≤ j / 2) :
    nodesPayloadWord ends j = 0 := by
  simp only [nodesPayloadWord, List.getElem?_eq_none h]

private theorem leafHash {s : MachineState} {seed leaf sp ret} {ends : List Node} {src : Word}
    (lk : LeafFixed s seed leaf sp ret) (hl : leaf < 512) (len : ends.length ≤ 22)
    (retAl : ret.toNat % 4 = 0) (hsp : 0x4000 ≤ sp.toNat) (pc : s.pc = 0x1228)
    (asrc : src = 0x400 ∨ src = 0x31f0) (hs : s.getReg .x10 = src)
    (mask : s.getReg .x25 = packedLeafHeader leaf ends)
    (zero1 : s.getMem (src + 8) = 0#64)
    (data : ∀ j < 46, s.getMem (src + BitVec.ofNat 64 (16+8*j)) = nodesPayloadWord ends j)
    (div : s.getReg .x31 = 140#64) :
    Run s (hQuery (wireWotsLeaf 3 0 leaf ends) >>= fun a => pure (a, ([] : List Node))) 18 800
      (fun z r => TreePost s z seed 0 leaf sp ret r.1 ∧ r.2 = []) := by
  let r := if src = 0x400 then compressFull.res else compressPad.res
  let call := r.toState s
  have lead : Steps image s 2 2 call := by
    rcases asrc with rfl | rfl
    · exact path_steps compressFull trivial (pin_entry (gp_entry lk.env pc) hs)
    · exact path_steps compressPad trivial (pin_entry (gp_entry lk.env pc) hs)
  have fetchCall : fetch image call = some (.base .ECALL) := by
    rcases asrc with rfl | rfl
    · exact path_ecall compressFull trivial rfl
    · exact path_ecall compressPad trivial rfl
  have h10 : call.getReg .x10 = src := by rcases asrc with rfl | rfl <;> rfl
  have h11 : call.getReg .x11 = BitVec.ofNat 64 (64 * 6) := by rcases asrc with rfl | rfl <;> rfl
  have h12 : call.getReg .x12 = 0x3200#64 := by
    rcases asrc with rfl | rfl <;> exact lk.env.response
  have service : call.getReg .x5 = 0#64 := by
    rcases asrc with rfl | rfl <;> exact lk.env.service
  have al : src.toNat % 8 = 0 := by rcases asrc with rfl | rfl <;> decide
  have range : src.toNat + 64 * 6 ≤ MEMORY_BYTES := by rcases asrc with rfl | rfl <;> decide
  have valid := hashArgumentsValid_of call src 0x3200 6 h10 h11 h12 (by decide) al range (by decide) (by decide)
  have word0 : call.getMem src = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 leaf 0 0 (hiMaskOf ends) := by
    have eq : call.getMem src = s.getReg .x25 := by
      rcases asrc with rfl | rfl <;> rfl
    rw [eq, mask]
    exact leafPacketHeader leaf ends hl len
  have memOther (a : Word) (ne : a ≠ src) : call.getMem a = s.getMem a := by
    rcases asrc with rfl | rfl
    · change (if a = 0x400 then _ else _) = _
      rw [if_neg ne]
      rfl
    · change (if a = 0x31f0 then _ else _) = _
      rw [if_neg ne]
      rfl
  have srcMem (j : Nat) (hj : j < 48) :
      src + BitVec.ofNat 64 (8*j) = BitVec.ofNat 64 (src.toNat + 8*j) := by
    rcases asrc with rfl | rfl <;> exact bv_ofNat_add _ _
  have packet : hashInput call = wireWotsLeaf 3 0 leaf ends := by
    have fit : src.toNat + 64 * 6 < 2 ^ 64 := by
      have m : MEMORY_BYTES < 2 ^ 64 := by decide
      omega
    rw [hashInput_of_memory call src 6 (by decide) h10 h11 al fit]
    unfold wireWotsLeaf wireCircuit
    apply mkQuery_congr
    intro j hj
    change j < 48 at hj
    by_cases zero : j = 0
    · subst j
      change call.getMem (src + 0#64) = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 leaf 0 0 (hiMaskOf ends)
      rw [BitVec.add_zero]
      exact word0
    have ne : src + BitVec.ofNat 64 (8*j) ≠ src := by
      intro eq
      have addr := congrArg BitVec.toNat eq
      have size : MEMORY_BYTES = 16777216 := rfl
      have fit : src.toNat + 8*j < 0x10000000 := by omega
      rw [srcMem _ hj, bv_ofNat_toNat_small fit] at addr
      omega
    rw [memOther _ ne, if_neg zero]
    by_cases one : j = 1
    · subst j
      exact zero1
    rw [if_neg one, show 8*j = 16 + 8*(j - 2) by omega]
    exact data (j-2) (by omega)
  refine (Run.pre lead ((Run.hash fetchCall service valid packet).bind (k' := 11) (c' := 14)
      fun u ans eq => ?_)).weaken (by decide) (by change 2 + (130*6+14) ≤ 800; decide) (fun _ _ h => h)
  subst u
  let u := writeHash call ans
  have memS : MemEqOutside scratch s call := by rcases asrc with rfl | rfl <;> exact staticFrame _ _ _ (by decide)
  have frame := memS.trans (MemEqOutside.grow (hashFrame call ans 0x3200 h12 (by decide))
    (big := scratch) (by decide))
  exact leafFinish (t := u) lk retAl hsp (by rcases asrc with rfl | rfl <;> rfl) h12 (ans) (houtFromHash call ans h12)
    (by rcases asrc with rfl | rfl <;> exact div) frame (by rcases asrc with rfl | rfl <;> exact lk.env.gp.symm)
    (by rcases asrc with rfl | rfl <;> rfl) (by rcases asrc with rfl | rfl <;> rfl)
    (by rcases asrc with rfl | rfl <;> rfl) (by rcases asrc with rfl | rfl <;> rfl)
    (by rcases asrc with rfl | rfl <;> rfl)

private theorem activeLeafHash {s : MachineState} {seed leaf sp ret ends}
    (lk : LeafFixed s seed leaf sp ret) (tab : EndTable s leaf ends) (len : ends.length = 22)
    (hl : leaf < 422) (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat)
    (pc : s.pc = 0x1228) (src : s.getReg .x10 = 0x400#64) (div : s.getReg .x31 = 140#64) :
    Run s (hQuery (wireWotsLeaf 3 0 leaf ends) >>= fun a => pure (a, ([] : List Node))) 19 801
      (fun z r => TreePost s z seed 0 leaf sp ret r.1 ∧ r.2 = []) := by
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
  have run := leafHash lk (by omega) (by omega : ends.length ≤ 22) retAl spMin pc
    (Or.inl rfl) src tab.mask (lk.env.clean 0x408 (by decide)) data div
  exact run.weaken (by decide) (by decide) (fun _ _ h => h)

private theorem padLeaf {s : MachineState} {seed leaf sp ret}
    (lk : LeafFixed s seed leaf sp ret) (idx : s.getReg .x22 = 0#64) (mask : s.getReg .x25 = packedLeafHeader leaf [])
    (pc : s.pc = 0x10a0) (lo : 422 ≤ leaf) (hl : leaf < 512)
    (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat) (div : s.getReg .x31 = 140#64) :
    Run s (htPadLeafM seed 3 0 leaf >>= fun a => pure (a, ([] : List Node))) 31 942
      (fun z r => TreePost s z seed 0 leaf sp ret r.1 ∧ r.2 = []) := by
  obtain ⟨lp, lppc, lx6, lregs, lmem⟩ := leafPre_step s pc
  let s1 := leafPre.res.toState s
  have lk1 : LeafFixed s1 seed leaf sp ret := lk.keep (lregs.mono (by decide)) (MemEqOutside.grow lmem (by decide))
  obtain ⟨cstep, cpc⟩ := leafChoose (s := s1) lppc ((lregs _ (by decide)).trans lk.index) lx6 hl
  let s2 := leafCheck.res.toState s1
  have cregs : RegsPreserved [] s1 s2 := SymState.regsPreserved rfl s1 _
  have lk2 : LeafFixed s2 seed leaf sp ret := lk1.keep (cregs.mono (by decide)) (fun _ _ => rfl)
  have s2pc : s2.pc = 0x10f8 := cpc.trans (if_neg (by omega))
  have idx2 : s2.getReg .x22 = BitVec.ofNat 64 (2 * 0) := by
    rw [cregs _ (by simp), lregs _ (by decide), idx]
  have pre := PrfPrefix_steps (pair := 0) lk2 idx2 s2pc hl (by decide)
  obtain ⟨lead, fetchCall, service, valid, packet, dst, frame⟩ := pre
  let call := PrfCall s2
  simp only [htPadLeafM, bind_assoc]
  refine (Run.pre (lp.trans (cstep.trans lead)) ((Run.hash fetchCall service valid packet).bind
      (k' := 21) (c' := 803) fun u ans eq => ?_)).weaken
    (by decide) (by change 7 + (130*1+803) ≤ 942; decide) (fun _ _ h => h)
  subst u
  let u := writeHash call ans
  let v := padJump.res.toState u
  let t := padTail.res.toState v
  let ends := [seedNode (ans.extractLsb' 0 128), seedNode (ans.extractLsb' 128 128)]
  have dstv : v.getReg .x12 = 0x3200#64 := dst
  have prep : Steps image u 3 3 t :=
    (path_steps padJump (s := u) trivial (entry u rfl)).trans
      (path_steps padTail (s := v) trivial (pin_entry (entry v rfl) dstv))
  have hm := hashFrame call ans 0x3200 dst (by decide)
  have h1 : MemEqOutside [(0,8),(0x3200,0x3220)] s s1 := MemEqOutside.grow lmem (by decide)
  have h2 : MemEqOutside [(0,8),(0x3200,0x3220)] s1 s2 := fun _ _ => rfl
  have h3 : MemEqOutside [(0,8),(0x3200,0x3220)] s2 call := MemEqOutside.grow frame (by decide)
  have h4 : MemEqOutside [(0,8),(0x3200,0x3220)] call u := MemEqOutside.grow hm (by decide)
  have h5 : MemEqOutside [(0,8),(0x3200,0x3220)] u t := fun _ _ => rfl
  have hm' : MemEqOutside scratch s t :=
    MemEqOutside.grow ((((h1.trans h2).trans h3).trans h4).trans h5) (by decide)
  have reg : RegsPreserved leafClob s t := by
    intro r hr
    cases r <;> first | rfl | exact lk.env.gp.symm | exact lk.env.response.symm |
      (exfalso; exact hr (by decide))
  have fixed' := lk.keep reg hm'
  have data (j : Nat) (hj : j < 46) : t.getMem (0x31f0+BitVec.ofNat 64 (16+8*j)) = nodesPayloadWord ends j := by
    have hw := writeHash_getMem_words call ans
    rw [dst] at hw
    by_cases h : j < 4
    · interval_cases j
      · exact hw.1.trans (nodeLo0_seedNode_lo _).symm
      · exact hw.2.1.trans (nodeLo1_seedNode_lo _).symm
      · exact hw.2.2.1.trans (nodeLo0_seedNode_hi _).symm
      · exact hw.2.2.2.trans (nodeLo1_seedNode_hi _).symm
    · rw [endpointWord_of_le j (by change 2 ≤ _; omega)]
      apply fixed'.env.clean
      simp only [zeros, List.mem_append, List.mem_map, List.mem_range]
      right
      refine ⟨j-4, by omega, ?_⟩
      change _ = BitVec.ofNat 64 0x31f0 + BitVec.ofNat 64 (16+8*j)
      rw [bv_ofNat_add]
      congr 1
      omega
  have m : t.getReg .x25 = packedLeafHeader leaf ends := by
    change s.getReg .x25 = packedLeafHeader leaf ends
    have same : packedLeafHeader leaf ends = packedLeafHeader leaf [] := by
      unfold packedLeafHeader packedLeafMask
      rw [hiMaskOf_pad2] <;> rfl
    exact mask.trans same.symm
  have run := leafHash fixed' hl (show ends.length ≤ 22 by change 2 ≤ 22; decide) retAl spMin rfl
    (Or.inr rfl) rfl m (fixed'.env.clean 0x31f8 (by decide)) data div
  exact (Run.pre prep run).weaken (by decide) (by decide) (fun z r h =>
    ⟨{ h.1 with frame := fun a ha => (h.1.frame a ha).trans (hm' a (scratch_below sp spMin a ha)) }, h.2⟩)

private theorem fullLeaf {s : MachineState} {seed : BitVec 128} {leaf : Nat} {sp ret : Word}
    (lk : LeafFixed s seed leaf sp ret) (idx0 : s.getReg .x22 = 0#64)
    (mask : s.getReg .x25 = packedLeafHeader leaf [])
    (hl : leaf < 422) (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat)
    (pc : s.pc = 0x10a0) :
    Run s (htLeafM seed 3 0 leaf none) 30750 154600
      (fun z r => TreePost s z seed 0 leaf sp ret r.1 ∧ r.2 = []) := by
  obtain ⟨lp, lppc, lx6, lregs, lmem⟩ := leafPre_step s pc
  let s1 := leafPre.res.toState s
  have lk1 : LeafFixed s1 seed leaf sp ret := lk.keep (lregs.mono (by decide)) (MemEqOutside.grow lmem (by decide))
  obtain ⟨cstep, cpc⟩ := leafChoose (s := s1) lppc ((lregs _ (by decide)).trans lk.index) lx6 (by omega)
  let s2 := leafCheck.res.toState s1
  have cregs : RegsPreserved [] s1 s2 := SymState.regsPreserved rfl s1 _
  have lk2 : LeafFixed s2 seed leaf sp ret := lk1.keep (cregs.mono (by decide)) (fun _ _ => rfl)
  have s2pc : s2.pc = 0x10a8 := cpc.trans (if_pos hl)
  obtain ⟨ep, epc, e10, e11, e12, e13, e14, e15, e21, e9, e1, eregs, emem⟩ :=
    pisEnv_steps lk2 s2pc
  let s3 := pisEnv.res.toState s2
  have reg35 (r : Reg) (hpre : r ∉ [.x6]) (henv : r ∉ pisEnvClob)
      (hp : r ∉ Machine.PisStartsProof.pisStartsClob) (hrr : r ∉ [.x1,.x3,.x5,.x11,.x12]) :
      ∀ {t4}, RegsPreserved Machine.PisStartsProof.pisStartsClob s3 t4 →
        (pisRestore.res.toState t4).getReg r = s.getReg r := by
    intro t4 pr
    exact ((SymState.regsPreserved rfl t4 _ r hrr).trans
      ((pr r hp).trans ((eregs r henv).trans
        ((cregs r (by simp)).trans (lregs r hpre)))))
  have mem03 (a : Word) : s3.getMem a = s.getMem a := rfl
  have sk3 : Machine.MemPreds.SkSeedInMem s3 seed := by
    refine ⟨?_, ?_⟩ <;> rw [mem03] <;> first | exact lk.env.seed0 | exact lk.env.seed1
  have psRaw := Machine.PisStartsProof.pisStarts_spec codeAt_pis s3 epc seed 3 0 leaf 22 0x1400 4
    (by decide) (by omega) (by decide) (by decide) (Or.inl rfl) (by decide) (by decide)
    (by decide) sk3 e10 e11 e12 e13 e14 e15
  have psRun : Run s3 (Machine.PisStartsProof.pisPrfPairM seed 3 0 leaf)
      (Machine.PisStartsProof.PIS_STEPS 22) (Machine.PisStartsProof.PIS_CYCLES 22)
      (fun t res => t.pc = 0x10d0 ∧ StartsAt t res.1 res.2 ∧
        RegsPreserved Machine.PisStartsProof.pisStartsClob s3 t ∧ MemEqOutside pisRanges s3 t) := by
    refine ⟨psRaw.conseq le_rfl ?_⟩
    rintro t res c ⟨hpc, htab, hregs, hmem, _, hcyc, _, _⟩ _
    refine ⟨⟨?_, htab, hregs, ?_⟩, hcyc⟩
    · rw [hpc, e1]; decide
    · simpa only [pisRanges, show 0x1400 + 22 * 2 ^ 4 = 0x1560 from by decide] using hmem
  have idealPairs : Scheme.htLeafPairsM seed 3 0 leaf none =
      (Machine.PisStartsProof.pisPrfPairM seed 3 0 leaf >>= fun pp =>
        Scheme.htLeafChainsM 3 0 leaf (pp.1.extractLsb' 0 128) (pp.1.extractLsb' 128 128)
          (pp.2.extractLsb' 0 128) (pp.2.extractLsb' 128 128) none 22 0 [] []) := by
    simp only [Scheme.htLeafPairsM, Machine.PisStartsProof.pisPrfPairM, bind_assoc,
      pure_bind, show htL 3 = 22 from rfl]
  simp only [htLeafM, idealPairs, bind_assoc]
  refine (Run.pre (lp.trans (cstep.trans ep)) (psRun.bind
    (k' := 30750 - 12 - Machine.PisStartsProof.PIS_STEPS 22)
    (c' := 154600 - 12 - Machine.PisStartsProof.PIS_CYCLES 22)
    fun s4 pp hs4 => ?_)).weaken (by decide) (by decide) (fun _ _ h => h)
  obtain ⟨p0, p1⟩ := pp
  obtain ⟨pc4, starts, preg, pmem⟩ := hs4
  have g3 : s3.getReg .x3 = 0x3000#64 := by
    rw [eregs _ (by decide), cregs _ (by simp), lregs _ (by decide)]
    exact lk.env.gp
  have g4 : s4.getReg .x3 = 0x3000#64 := (preg _ (by decide)).trans g3
  obtain ⟨rp, rpc, r1, r5, r11, r12, rregs, rmem⟩ := pisRestore_steps s4 g4 pc4
  let s5 := pisRestore.res.toState s4
  have m35 : MemEqOutside pisRanges s s5 := fun a ha =>
    ((MemEqOutside.grow rmem (big := pisRanges) (by decide)) a ha).trans ((pmem a ha).trans (mem03 a))
  have env5 : Env s5 seed :=
    Env.keepPis lk.env lk.env.gp.symm
      (by rw [r5]; exact lk.env.service.symm)
      r12 r11 m35
  have ret5 : s4.getReg .x9 = ret := (preg _ (by decide)).trans e9
  have lk5 : LeafFixed s5 seed leaf sp ret :=
    ⟨env5, reg35 .x2 (by decide) (by decide) (by decide) (by decide) preg |>.trans lk.stack,
      reg35 .x18 (by decide) (by decide) (by decide) (by decide) preg |>.trans lk.height,
      reg35 .x19 (by decide) (by decide) (by decide) (by decide) preg |>.trans lk.index,
      by rw [r1, ret5],
      reg35 .x24 (by decide) (by decide) (by decide) (by decide) preg |>.trans lk.header⟩
  have tab5 : EndTable s5 leaf [] :=
    ⟨by rw [reg35 .x22 (by decide) (by decide) (by decide) (by decide) preg, idx0]; rfl,
      (reg35 .x25 (by decide) (by decide) (by decide) (by decide) preg).trans mask, by simp⟩
  have starts5 : StartsAt s5 p0 p1 :=
    StartsAt.keep starts (MemEqOutside.grow rmem (by simp))
  have cur5 : s5.getReg .x21 = BitVec.ofNat 64 (0x1400 + 16 * 0) :=
    (rregs _ (by decide)).trans ((preg _ (by decide)).trans e21)
  have cl := chainLoop seed leaf sp ret hl p0 p1 22 0 [] s5 rfl rfl
    (by rw [if_neg (by decide)]; exact rpc) (fun h => absurd h (by decide)) (fun _ => cur5) lk5 tab5 starts5
  refine (Run.pre rp (cl.bind
    (k' := 19) (c' := 801) fun u res hres => ?_)).weaken
    (by simp only [Machine.PisStartsProof.PIS_STEPS]; omega)
    (by simp only [Machine.PisStartsProof.PIS_CYCLES, ORACLE_QUERY_RISCV_CYCLES]; omega)
    (fun _ _ h => h)
  obtain ⟨ends, mids⟩ := res
  obtain ⟨upc, ulk, utab, ulen, umids, umem, usrc, udiv⟩ := hres
  subst umids
  have hash := activeLeafHash ulk utab ulen hl retAl spMin upc usrc udiv
  refine hash.weaken (by decide) (by decide) ?_
  have pisBelow (a : Word) (ha : sp.toNat ≤ a.toNat) :
      ∀ e ∈ pisRanges, a.toNat < e.1 ∨ e.2 ≤ a.toNat := by
    intro e he
    simp only [pisRanges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> dsimp only <;> omega
  intro z r hz
  refine ⟨{ hz.1 with frame := fun a ha => ((hz.1.frame a ha).trans (umem a (scratch_below sp spMin a ha))).trans (m35 a (pisBelow a ha)) }, hz.2⟩

private theorem leafRun {s : MachineState} {seed : BitVec 128} {b : Nat} {sp ret : Word}
    (env : Env s seed) (pc : s.pc = 0x1090) (stack : s.getReg .x2 = sp)
    (height : s.getReg .x18 = 0#64) (index : s.getReg .x19 = BitVec.ofNat 64 b)
    (ra : s.getReg .x1 = ret) (retAl : ret.toNat % 4 = 0) (spMin : 0x4000 ≤ sp.toNat)
    (bound : b < 512) (div : 0 < b → s.getReg .x31 = 140#64) :
    Run s (treehashM seed 3 0 none none 0 b) 31000 160000
      (fun z r => TreePost s z seed 0 b sp ret r.1) := by
  let t := leaf.res.toState s
  have pre : Steps image s 4 4 t := path_steps leaf trivial (gp_entry env pc)
  have fixed' : LeafFixed t seed b sp ret :=
    ⟨env.keep env.gp.symm rfl env.response env.requestLen (fun _ _ => rfl), stack, height, index, ra, by change (s.getReg .x19 <<< 16) ||| 0x3000#64 = _; rw [index, BitVec.or_comm]⟩
  have mask : t.getReg .x25 = packedLeafHeader b [] := by
    change ((s.getReg .x19 <<< 16) ||| 0x3000#64) ||| 256#64 = _
    rw [index, BitVec.or_comm (BitVec.ofNat 64 b <<< 16) 0x3000#64]
    exact BitVec.or_comm _ _
  have frame (z : MachineState) (raw : BitVec 256) (r : TreePost t z seed 0 b sp ret raw) :
      TreePost s z seed 0 b sp ret raw :=
    { r with frame := fun a ha => r.frame a ha }
  simp only [treehashM, show htN 3 = 422 from rfl]
  by_cases act : b < 422
  · rw [if_pos act]
    have full := fullLeaf fixed' rfl mask act retAl spMin rfl
    have adapt := full.map (fun p => (p.1, ([] : List Node), p.2))
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] at adapt
    refine (Run.pre pre adapt).weaken (by decide) (by decide) ?_
    intro z result hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact frame z r.1 hr.1
  · rw [if_neg act]
    have pad := padLeaf fixed' rfl mask rfl (by omega) bound retAl spMin (div (by omega))
    have adapt := pad.map (fun p => (p.1, ([] : List Node), p.2))
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def] at adapt
    refine (Run.pre pre adapt).weaken (by decide) (by decide) ?_
    intro z result hz
    obtain ⟨r, hr, rfl⟩ := hz
    exact frame z r.1 hr.1

private structure Stack (sp : Word) (h : Nat) : Prop where
  lower : 0x4000 + 24*h ≤ sp.toNat
  upper : sp.toNat ≤ MEMORY_BYTES
  aligned : sp.toNat % 8 = 0

private abbrev childStack (sp : Word) : Word := sp + (-24 : Word)

private theorem childStack_toNat {sp : Word} {h : Nat} (stk : Stack sp (h+1)) :
    (childStack sp).toNat = sp.toNat - 24 := by
  have repr : BitVec.ofNat 64 sp.toNat = sp := by simp
  change (sp + (-24 : Word)).toNat = _
  conv_lhs => rw [← repr]
  change (BitVec.ofNat 64 sp.toNat + BitVec.ofNat 64 (2^64-24)).toNat = _
  rw [bv_ofNat_add_neg_nat (k := 24) (by have := stk.lower; omega) sp.isLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem Stack.child {sp : Word} {h : Nat} (stk : Stack sp (h+1)) : Stack (childStack sp) h := by
  have he := childStack_toNat stk
  obtain ⟨lo, hi, al⟩ := stk
  exact ⟨by rw [he]; omega, by rw [he]; omega, by rw [he]; omega⟩

private theorem slotAccess {sp : Word} {h offset : Nat} (stk : Stack sp (h+1))
    (hoff : offset = 0 ∨ offset = 8 ∨ offset = 16) :
    accessValid (childStack sp + BitVec.ofNat 64 offset) 8 = true := by
  have stkNat := childStack_toNat stk
  obtain ⟨lo, hi, al⟩ := stk
  have hoff' : offset < 24 := by omega
  have sz : MEMORY_BYTES = 16777216 := rfl
  have addr : (childStack sp + BitVec.ofNat 64 offset).toNat = sp.toNat - 24 + offset := by
    rw [BitVec.toNat_add, stkNat, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  apply accessValid_of_nat _ 8 <;> rw [addr] <;> omega

private theorem imm_32 (sp : Word) : childStack sp + 24#64 = sp := by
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
    (eq : ∀ a, a ≠ childStack sp + 8 → a ≠ childStack sp + 16 → t.getMem a = s.getMem a) :
    ∀ a, sp.toNat ≤ (a : Word).toNat → t.getMem a = s.getMem a := by
  intro a ha
  have bounds := stack.lower
  have up := stack.upper
  have sz : MEMORY_BYTES = 16777216 := rfl
  have al (n : Nat) (hn : n ≤ 16) : (childStack sp + BitVec.ofNat 64 n).toNat = sp.toNat - 24 + n := by
    rw [BitVec.toNat_add, childStack_toNat stack, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  apply eq <;> intro ha'
  · rw [ha'] at ha
    change sp.toNat ≤ (childStack sp + BitVec.ofNat 64 8).toNat at ha
    rw [al 8 (by decide)] at ha
    omega
  · rw [ha'] at ha
    change sp.toNat ≤ (childStack sp + BitVec.ofNat 64 16).toNat at ha
    rw [al 16 (by decide)] at ha
    omega

private theorem childFrameWord {sp : Word} {h n : Nat} (stk : Stack sp (h+1)) (hn : n ≤ 16) :
    (childStack sp).toNat ≤ (childStack sp + BitVec.ofNat 64 n).toNat := by
  have hi := stk.upper
  have sz : MEMORY_BYTES = 16777216 := rfl
  rw [childStack_toNat stk, BitVec.toNat_add, childStack_toNat stk, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private def treeMergeIdeal (b h : Nat) (left right : BitVec 256) :
    OracleComp HashSpec (BitVec 256 × List Node × List Node) := do
  let ans ← hQuery (wireH 3 0 b h (merkleNodeOf left) (merkleNodeOf right))
  pure (ans, [], [])

private theorem treeMerge {s : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (env : Env s seed) (stk : Stack sp (h+1)) (retAl : ret.toNat % 4 = 0)
    (pc : s.pc = 0x104c) (spReg : s.getReg .x2 = childStack sp)
    (height : s.getReg .x18 = BitVec.ofNat 64 h) (index : s.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex (h+1) b))
    (hb : b < 512) (hh : h < 9) (bound : (b+1)*2^(h+1) ≤ 512) (leftRaw rightRaw : BitVec 256)
    (origin : MachineState)
    (earlier : ∀ a : Word, sp.toNat ≤ a.toNat → s.getMem a = origin.getMem a)
    (saved : s.getMem (childStack sp) = ret)
    (left0 : s.getMem (childStack sp + 8) = nodeLo0 (merkleNodeOf leftRaw))
    (left1 : s.getMem (childStack sp + 16) = nodeLo1 (merkleNodeOf leftRaw))
    (right0 : s.getReg .x14 = nodeLo0 (merkleNodeOf rightRaw))
    (right1 : s.getReg .x15 = nodeLo1 (merkleNodeOf rightRaw)) (div : s.getReg .x31 = 140#64) :
    Run s (treeMergeIdeal b h leftRaw rightRaw) 32 170
      (fun z r => TreePost origin z seed (h+1) b sp ret r.1) := by
  unfold treeMergeIdeal
  let call := merge.res.toState s
  have obl : merge.res.obligs s := by
    change accessValid (s.getReg .x2 + 16) 8 = true ∧ accessValid (s.getReg .x2 + 8) 8 = true ∧
      accessValid (s.getReg .x2 + 0#64) 8 = true
    rw [spReg]
    exact ⟨slotAccess stk (offset := 16) (by decide), slotAccess stk (offset := 8) (by decide),
      slotAccess stk (offset := 0) (by decide)⟩
  have lead : Steps image s 17 17 call := path_steps merge obl (gp_entry env pc)
  have fetchCall := path_ecall merge (s := s) obl rfl
  have dst : call.getReg .x12 = 0x3200#64 := env.response
  have hIdx : BinOp.eval .srl (s.getReg .x19) (s.getReg .x18 + 1#64) = BitVec.ofNat 64 b := by
    change s.getReg .x19 >>> ((s.getReg .x18 + 1#64).toNat % 64) = _
    rw [index, height, bv_ofNat_add, bv_ofNat_toNat_small (by omega),
      Nat.mod_eq_of_lt (by omega : h+1 < 64)]
    exact parentIndex h b bound
  have head : call.getMem 0x3600 =
      packHdr0 TAG_CIRCUIT KIND_H_HT 3 b h 0 (hiMaskOf [merkleNodeOf leftRaw,merkleNodeOf rightRaw]) := by
    have maskZero : hiMaskOf [merkleNodeOf leftRaw,merkleNodeOf rightRaw] = 0 := by
      exact hiMaskOf_eq_zero _ (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> apply merkle_hi_zero)
    change (((BinOp.eval .srl (s.getReg .x19) (s.getReg .x18 + 1#64)) <<< 16) ||| s.getReg .x12) ||| (s.getReg .x18 <<< 28) = _
    rw [hIdx, height, maskZero, env.response]
    exact mergeHdr b h hb hh
  have packet : hashInput call = wireH 3 0 b h (merkleNodeOf leftRaw) (merkleNodeOf rightRaw) := by
    rw [hashInput_of_memory call 0x3600 1 (by decide) rfl env.requestLen (by decide) (by decide)]
    unfold wireH wireCircuit
    apply mkQuery_congr
    intro j hj
    interval_cases j
    · exact head
    · exact env.clean 0x3608 (by decide)
    · change s.getMem (s.getReg .x2 + 8) = _
      rw [spReg]; exact left0
    · change s.getMem (s.getReg .x2 + 16) = _
      rw [spReg]; exact left1
    · exact right0
    · exact right1
    · exact env.clean 0x3630 (by decide)
    · exact env.clean 0x3638 (by decide)
  have valid := hashArgumentsValid_of call 0x3600 0x3200 1 rfl env.requestLen dst
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine (Run.pre lead ((Run.hash fetchCall env.service valid packet).bind (k' := 10) (c' := 13)
    fun u ans eq => ?_)).weaken (by decide) (by change 17+(130*1+13) ≤ 170; decide) (fun _ _ hp => hp)
  subst u
  let t := writeHash call ans
  have m1 := staticFrame merge.res s scratch (by decide)
  have m2 := MemEqOutside.grow (hashFrame call ans 0x3200 dst (by decide)) (big := scratch) (by decide)
  have m := m1.trans m2
  have retWord : t.getReg .x1 = ret := by
    change s.getMem (s.getReg .x2) = ret
    rw [spReg]
    exact saved
  have htSp : t.getReg .x2 = sp := by
    change s.getReg .x2 + 24#64 = sp
    rw [spReg, imm_32]
  have htH : t.getReg .x18 = BitVec.ofNat 64 (h+1) := by
    change s.getReg .x18 + 1#64 = _
    rw [height, bv_ofNat_add]
  have hout : ResponseAt t ans := houtFromHash call ans dst
  obtain ⟨rpath, lo, hi, raw0, raw1, frame⟩ := pureReturn t ans rfl dst hout div
  have finished : MemEqOutside scratch s _ := m.trans (t := t) frame
  refine (Run.done (ans, [], []) rpath).weaken (by decide) (by decide) ?_
  rintro _ _ ⟨rfl,rfl⟩
  refine ⟨?_, env.keep env.gp.symm rfl rfl rfl finished, htSp, htH, index, lo, hi, raw0, raw1, div,
    fun a ha => (finished a (scratch_below sp (by have := stk.lower; omega) a ha)).trans (earlier a ha)⟩
  change t.getReg .x1 &&& ~~~1#64 = ret
  rw [retWord, pack_return ret retAl]

private def treeSteps : Nat → Nat
  | 0 => 31001
  | h + 1 => 2 * treeSteps h + 42
private def treeCycles : Nat → Nat
  | 0 => 160001
  | h + 1 => 2 * treeCycles h + 180

-- The leftmost leaf initializes the divisor with a full chain. Every subsequent
-- leaf and both children of each merge return with the same divisor in t6.
private def TreeRunner (seed : BitVec 128) (h : Nat) : Prop :=
    ∀ b (s : MachineState) (sp ret : Word), h ≤ 9 → (b+1)*2^h ≤ 512 → Stack sp h →
      ret.toNat % 4 = 0 → s.pc = 0x1028 → s.getReg .x2 = sp →
      s.getReg .x18 = BitVec.ofNat 64 h → s.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h b) →
      s.getReg .x1 = ret → Env s seed → (0 < b → s.getReg .x31 = 140#64) →
      Run s (treehashM seed 3 0 none none h b) (treeSteps h) (treeCycles h)
        (fun z r => TreePost s z seed h b sp ret r.1)

private theorem treeRun_zero (seed : BitVec 128) : TreeRunner seed 0 := by
  unfold TreeRunner
  intro b s sp ret hh bound stk retAl pc spReg height idx ra env div
  let t := treeBranch.res.toState s
  have p : Steps image s 1 1 t :=
    block_steps treeBranch (atPC _ 10 rfl (by decide)) trivial (entry s pc)
  have ht : t.pc = 0x1090 := by
    change (if s.getReg .x18 == 0#64 then (0x1090 : Word) else 0x102c) = _
    rw [height]; rfl
  have e : Env t seed := env.keep rfl rfl env.response env.requestLen (fun _ _ => rfl)
  have leafBound : b < 512 := nodeIndexBound 0 b bound
  have sub : Run t (treehashM seed 3 0 none none 0 b) 31000 160000
      (fun z r => TreePost t z seed 0 b sp ret r.1) :=
    leafRun e ht spReg height (by
      change s.getReg .x19 = BitVec.ofNat 64 b
      simpa [firstLeafIndex] using idx) ra retAl stk.lower leafBound div
  refine (Run.pre p sub).weaken (by decide) (by decide) ?_
  intro z r hp
  exact { hp with frame := fun a ha => hp.frame a ha }


private theorem enterLeft {s : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (hh : h+1 ≤ 9) (stk : Stack sp (h+1)) (pc : s.pc = 0x1028)
    (spReg : s.getReg .x2 = sp) (height : s.getReg .x18 = BitVec.ofNat 64 (h+1))
    (idx : s.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex (h+1) b)) (ra : s.getReg .x1 = ret) (env : Env s seed) :
    ∃ l, Steps image s 5 5 l ∧ l.pc = 0x1028 ∧ l.getReg .x2 = childStack sp ∧
      l.getReg .x18 = BitVec.ofNat 64 h ∧ l.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2*b)) ∧
      l.getReg .x1 = 0x103c ∧ Env l seed ∧ l.getMem (childStack sp) = ret ∧
      (∀ a : Word, a ≠ childStack sp → l.getMem a = s.getMem a) ∧ l.getReg .x31 = s.getReg .x31 := by
  let r := treeBranch.res.toState s
  let l := left.res.toState r
  have branch : Steps image s 1 1 r :=
    block_steps treeBranch (atPC _ 10 rfl (by decide)) trivial (entry s pc)
  have rpc : r.pc = 0x102c := by
    change (if s.getReg .x18 == 0#64 then (0x1090 : Word) else 0x102c) = _
    rw [height]
    simp only [beq_false_of_ne (ofNat64_ne (a := h+1) (b := 0) (by omega) (by decide) (by omega)),
      Bool.false_eq_true, if_false]
  have lObl : left.res.obligs r := by
    change accessValid (s.getReg .x2 + (-24 : Word)) 8 = true
    rw [spReg]
    simpa only [BitVec.add_zero] using slotAccess stk (offset := 0) (by decide)
  have lPre : Steps image r 4 4 l := path_steps left lObl (entry _ rpc)
  have lWord (a : Word) : l.getMem a =
      if a = childStack sp then s.getReg .x1 else s.getMem a := by
    change (if a = s.getReg .x2 + (-24 : Word) then s.getReg .x1 else s.getMem a) = _
    rw [spReg]
  have lFrame : ∀ a, a ≠ childStack sp → l.getMem a = s.getMem a := by
    intro a ne
    rw [lWord, if_neg ne]
  have lSaved : l.getMem (childStack sp) = ret := by
    rw [lWord, if_pos rfl, ra]
  have lStack : l.getReg .x2 = childStack sp := by change s.getReg .x2 + (-24 : Word) = _; rw [spReg]
  have lH : l.getReg .x18 = BitVec.ofNat 64 h := by
    change s.getReg .x18 + 0xffffffffffffffff#64 = _
    rw [height, bv_ofNat_add_neg1 (n := h) (by omega)]
  have lIndex : l.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2*b)) := by
    change s.getReg .x19 = _
    rw [idx, leftIndex]
  have lEnv : Env l seed := by
    refine ⟨env.gp, env.service, env.response, env.requestLen, (lFrame _ ?_).trans env.seed0, (lFrame _ ?_).trans env.seed1, ?_⟩
    · intro e
      have low := stk.child.lower
      rw [← e] at low
      change 0x4000 + 24*h ≤ 16 at low
      omega
    · intro e
      have low := stk.child.lower
      rw [← e] at low
      change 0x4000 + 24*h ≤ 24 at low
      omega
    · intro a ha
      refine (lFrame _ ?_).trans (env.clean a ha)
      intro e
      have low := stk.child.lower
      rw [← e] at low
      have high : a.toNat < 0x4000 := by
        simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
        rcases ha with ha | ⟨i, hi, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · rw [bv_ofNat_toNat_small (by omega)]; omega
      omega
  exact ⟨l, branch.trans lPre, rfl, lStack, lH, lIndex, rfl, lEnv, lSaved, lFrame, rfl⟩

private theorem enterRight {u : MachineState} {seed : BitVec 128} {b h : Nat} {sp : Word}
    (stk : Stack sp (h+1)) (pc : u.pc = 0x103c)
    (spReg : u.getReg .x2 = childStack sp) (height : u.getReg .x18 = BitVec.ofNat 64 h)
    (idx : u.getReg .x19 = BitVec.ofNat 64 (lastLeafIndex h (2*b))) (env : Env u seed) :
    ∃ v, Steps image u 4 4 v ∧ v.pc = 0x1028 ∧ v.getReg .x2 = childStack sp ∧
      v.getReg .x18 = BitVec.ofNat 64 h ∧ v.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2*b+1)) ∧
      v.getReg .x1 = 0x104c ∧ Env v seed ∧
      (∀ a : Word, v.getMem a =
        if a = childStack sp + 16 then u.getReg .x15 else if a = childStack sp + 8 then
          u.getReg .x14 else u.getMem a) ∧
      (∀ a : Word, a ≠ childStack sp + 8 → a ≠ childStack sp + 16 → v.getMem a = u.getMem a) ∧
      (∀ a : Word, sp.toNat ≤ a.toNat → v.getMem a = u.getMem a) ∧ v.getReg .x31 = u.getReg .x31 := by
  let v := right.res.toState u
  have rObl : right.res.obligs u := by
    change accessValid (u.getReg .x2 + 16) 8 = true ∧ accessValid (u.getReg .x2 + 8) 8 = true
    rw [spReg]
    exact ⟨slotAccess stk (offset := 16) (by decide), slotAccess stk (offset := 8) (by decide)⟩
  have prep : Steps image u 4 4 v := path_steps right rObl (entry _ pc)
  have rWord (a : Word) : v.getMem a =
      if a = childStack sp + 16 then u.getReg .x15 else if a = childStack sp + 8 then
        u.getReg .x14 else u.getMem a := by
    change (if a = u.getReg .x2 + 16 then u.getReg .x15 else if a = u.getReg .x2 + 8 then
      u.getReg .x14 else u.getMem a) = _
    rw [spReg]
  have rFrame (a : Word) (n₁ : a ≠ childStack sp + 8) (n₂ : a ≠ childStack sp + 16) :
      v.getMem a = u.getMem a := by
    rw [rWord, if_neg n₁, if_neg n₂]
  have rIndex : v.getReg .x19 = BitVec.ofNat 64 (firstLeafIndex h (2*b+1)) := by
    change u.getReg .x19 + 1#64 = _
    rw [idx, rightIndex]
  have frameV := frameFromBeforePair stk rFrame
  have rEnv : Env v seed := by
    have early (a : Word) (ha : a.toNat < 0x4000) : v.getMem a = u.getMem a := by
      apply rFrame <;> intro e
      · rw [e] at ha
        change (childStack sp + BitVec.ofNat 64 8).toNat < 0x4000 at ha
        have := childFrameWord stk (n := 8) (by decide)
        have := stk.child.lower
        omega
      · rw [e] at ha
        change (childStack sp + BitVec.ofNat 64 16).toNat < 0x4000 at ha
        have := childFrameWord stk (n := 16) (by decide)
        have := stk.child.lower
        omega
    refine ⟨env.gp, env.service, env.response, env.requestLen, (early _ (by decide)).trans env.seed0,
      (early _ (by decide)).trans env.seed1, fun a ha => (early _ ?_).trans (env.clean a ha)⟩
    simp only [zeros, List.mem_append, List.mem_map, List.mem_range] at ha
    rcases ha with ha | ⟨i, hi, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [bv_ofNat_toNat_small (by omega)]; omega
  exact ⟨v, prep, rfl, spReg, height, rIndex, rfl, rEnv, rWord, rFrame, frameV, rfl⟩

private def treeRightIdeal (seed : BitVec 128) (h b : Nat) (left : BitVec 256 × List Node × List Node) :
    OracleComp HashSpec (BitVec 256 × List Node × List Node) :=
  treehashM seed 3 0 none none h (2*b+1) >>= fun right => treeMergeIdeal b h left.1 right.1

private theorem treehashM_unroll (seed : BitVec 128) (h b : Nat) :
    treehashM seed 3 0 none none (h+1) b =
      (treehashM seed 3 0 none none h (2*b) >>= treeRightIdeal seed h b) := by
  simp only [treehashM, treeRightIdeal, treeMergeIdeal]
  apply bind_congr
  rintro ⟨left, al, sl⟩
  apply bind_congr
  rintro ⟨right, ar, sr⟩
  first | rfl | unfold treeMergeIdeal; rfl

private theorem finishMerge {s l u v w : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (hh : h+1 ≤ 9) (bound : (b+1)*2^(h+1) ≤ 512) (stk : Stack sp (h+1))
    (retAl : ret.toNat % 4 = 0) (rawL rawR : BitVec 256)
    (hp : TreePost l u seed h (2*b) (childStack sp) 0x103c rawL)
    (hw : TreePost v w seed h (2*b+1) (childStack sp) 0x104c rawR)
    (rWord : ∀ a : Word, v.getMem a =
        if a = childStack sp + 16 then u.getReg .x15 else if a = childStack sp + 8 then
          u.getReg .x14 else u.getMem a)
    (rFrame : ∀ a : Word, a ≠ childStack sp + 8 → a ≠ childStack sp + 16 → v.getMem a = u.getMem a)
    (frameV : ∀ a : Word, sp.toNat ≤ a.toNat → v.getMem a = u.getMem a)
    (lSaved : l.getMem (childStack sp) = ret)
    (lFrame : ∀ a : Word, a ≠ childStack sp → l.getMem a = s.getMem a) :
    Run w (treeMergeIdeal b h rawL rawR) 32 170 (fun z r => TreePost s z seed (h+1) b sp ret r.1) := by
  have keep0 : (childStack sp).toNat ≤ (childStack sp).toNat := le_rfl
  have keep8 : (childStack sp).toNat ≤ (childStack sp + 8).toNat :=
    childFrameWord stk (n := 8) (by decide)
  have keep16 : (childStack sp).toNat ≤ (childStack sp + 16).toNat :=
    childFrameWord stk (n := 16) (by decide)
  have slot_ne (i j : Word) (ne : i ≠ j) : childStack sp + i ≠ childStack sp + j :=
    fun eq => ne ((BitVec.add_right_inj (childStack sp)).mp eq)
  have ne8 : childStack sp ≠ childStack sp + 8 := by
    simpa only [BitVec.add_zero] using slot_ne 0#64 8 (by decide)
  have ne16 : childStack sp ≠ childStack sp + 16 := by
    simpa only [BitVec.add_zero] using slot_ne 0#64 16 (by decide)
  have keepRA : w.getMem (childStack sp) = ret :=
    (hw.frame _ keep0).trans ((rFrame _ ne8 ne16).trans ((hp.frame _ keep0).trans lSaved))
  have got0 : w.getMem (childStack sp + 8) = nodeLo0 (merkleNodeOf rawL) := by
    have read := rWord (childStack sp + 8)
    rw [if_neg (slot_ne 8 16 (by decide)), if_pos rfl] at read
    exact (hw.frame _ keep8).trans (read.trans hp.lo)
  have got1 : w.getMem (childStack sp + 16) = nodeLo1 (merkleNodeOf rawL) := by
    have read := rWord (childStack sp + 16)
    rw [if_pos rfl] at read
    exact (hw.frame _ keep16).trans (read.trans hp.hi)
  have beforeMerge (x : Word) (hx : sp.toNat ≤ x.toNat) : w.getMem x = s.getMem x := by
    have lower : (childStack sp).toNat ≤ sp.toNat := by
      rw [childStack_toNat stk]
      exact Nat.sub_le _ _
    have hc := lower.trans hx
    have mv : w.getMem x = v.getMem x := hw.frame x hc
    have mu : v.getMem x = u.getMem x := frameV x hx
    have ml : u.getMem x = l.getMem x := hp.frame x hc
    have ms : l.getMem x = s.getMem x := frameFromBeforePush (s := s) (t := l) stk lFrame x hx
    exact mv.trans (mu.trans (ml.trans ms))
  have hb : b < 512 := nodeIndexBound (h+1) b bound
  have hh' : h < 9 := Nat.lt_of_succ_le hh
  have finished : Run w (treeMergeIdeal b h rawL rawR) 32 170
      (fun z r => TreePost s z seed (h+1) b sp ret r.1) :=
    treeMerge (s := w) (b := b) (h := h) (seed := seed) (sp := sp) (ret := ret)
      hw.env stk retAl hw.pc hw.stack hw.height (by rw [hw.index, rightLastLeaf]) hb hh' bound rawL rawR
      s beforeMerge keepRA got0 got1 hw.lo hw.hi hw.divisor
  exact finished

private theorem runRightSubtree {s l u : MachineState} {seed : BitVec 128} {b h : Nat} {sp ret : Word}
    (hh : h+1 ≤ 9) (bound : (b+1)*2^(h+1) ≤ 512) (stk : Stack sp (h+1)) (retAl : ret.toNat % 4 = 0)
    (ih : TreeRunner seed h) (rawL : BitVec 256) (authL savedL : List Node)
    (hp : TreePost l u seed h (2*b) (childStack sp) 0x103c rawL)
    (lSaved : l.getMem (childStack sp) = ret)
    (lFrame : ∀ a : Word, a ≠ childStack sp → l.getMem a = s.getMem a) :
    Run u (treeRightIdeal seed h b (rawL, authL, savedL)) (treeSteps h + 36) (treeCycles h + 174)
      (fun z r => TreePost s z seed (h+1) b sp ret r.1) := by
  unfold TreeRunner at ih
  have cb := boundedChild bound
  obtain ⟨v, prep, vPC, vSP, vH, rIndex, vRA, rEnv, rWord, rFrame, frameV, rDiv⟩ :=
    enterRight stk hp.pc hp.stack hp.height hp.index hp.env
  have other := ih (2*b+1) v (childStack sp) 0x104c (by omega) cb.2 stk.child (by decide)
    vPC vSP vH rIndex vRA rEnv (fun _ => rDiv.trans hp.divisor)
  let next (right : BitVec 256 × List Node × List Node) := treeMergeIdeal b h rawL right.1
  have rightAndMerge :
      Run v (treehashM seed 3 0 none none h (2*b+1) >>= next) (treeSteps h + 32) (treeCycles h + 170)
        (fun z r => TreePost s z seed (h+1) b sp ret r.1) := by
    refine other.bind (q := next) (k' := 32) (c' := 170) ?_
    intro w result hw
    rcases result with ⟨rawR, authR, savedR⟩
    change Run w (treeMergeIdeal b h rawL rawR) 32 170 _
    exact finishMerge hh bound stk retAl rawL rawR hp hw rWord rFrame frameV lSaved lFrame
  unfold treeRightIdeal
  exact (Run.pre prep rightAndMerge).weaken (by omega) (by omega) (fun _ _ hp => hp)

private theorem treeRun_succ (seed : BitVec 128) (h : Nat) (ih : TreeRunner seed h) :
    TreeRunner seed (h+1) := by
  unfold TreeRunner
  have subtree := ih
  unfold TreeRunner at subtree
  intro b s sp ret hh bound stk retAl pc spReg height idx ra env div
  obtain ⟨l, lPre, lPC, lSP, lH, lIndex, lRA, lEnv, lSaved, lFrame, lDiv⟩ :=
    enterLeft hh stk pc spReg height idx ra env
  have cb := boundedChild bound
  have first := subtree (2*b) l (childStack sp) 0x103c (by omega) cb.1 stk.child (by decide) lPC lSP lH lIndex lRA lEnv
    (fun earlier => lDiv.trans (div (by omega)))
  rw [treehashM_unroll]
  refine (Run.pre lPre (first.bind (q := treeRightIdeal seed h b) (k' := treeSteps h + 36) (c' := treeCycles h + 174)
    fun u a hp => ?_)).weaken (by simp [treeSteps]; omega) (by simp [treeCycles]; omega) (fun _ _ hz => hz)
  rcases a with ⟨rawL, authL, savedL⟩
  exact runRightSubtree hh bound stk retAl ih rawL authL savedL hp lSaved lFrame

private theorem treeRun_root (seed : BitVec 128) : TreeRunner seed 9 := by
  refine treeRun_succ seed 8 ?_
  refine treeRun_succ seed 7 ?_
  refine treeRun_succ seed 6 ?_
  refine treeRun_succ seed 5 ?_
  refine treeRun_succ seed 4 ?_
  refine treeRun_succ seed 3 ?_
  refine treeRun_succ seed 2 ?_
  refine treeRun_succ seed 1 ?_
  refine treeRun_succ seed 0 ?_
  exact treeRun_zero seed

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
  have pre : Steps image s 6 6 t := path_steps setup trivial (entry s pc)
  have env : Env t (skSeedOf sk) := by
    refine ⟨rfl, loadedZeroReg sk .x5 (by decide), rfl, rfl, sk0, sk1, ?_⟩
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
  have recurse := treeRun_root (skSeedOf sk)
  unfold TreeRunner at recurse
  have run := recurse 0 t (BitVec.ofNat 64 MEMORY_BYTES) 0x1018
    (by decide) (by decide) stack (by decide) rfl sp rfl (by
      change (loaded sk).getReg .x19 = 0#64
      exact loadedZeroReg sk .x19 (by decide)) rfl env (by intro h; omega)
  have hs : Run s (treehashM (skSeedOf sk) 3 0 none none 9 0) (6 + treeSteps 9) (6 + treeCycles 9)
      (fun z r => TreePost t z (skSeedOf sk) 9 0 (BitVec.ofNat 64 MEMORY_BYTES) 0x1018 r.1) :=
    Run.pre pre run
  have withFinish := SimRun.then_steps hs.sim (f := fun z => finish.res.toState z) (k := 5) (cyc := 5)
    (fun z _ _ hz _ => path_steps finish trivial (entry z hz.1.pc))
  have assembled := withFinish.map (fun r => some (pkRootOf r.1))
  have ideal : (fun r : BitVec 256 × List Node × List Node => some (pkRootOf r.1)) <$>
      treehashM (skSeedOf sk) 3 0 none none 9 0 = keygenIdeal sk := by
    unfold keygenIdeal
    rw [map_eq_bind_pure_comp]
    congr 1
  rw [ideal] at assembled
  refine assembled.halt (fuel := CYCLE_LIMIT) (by decide) ?_
  rintro z out cost ⟨r, ⟨u, base, ⟨post, bound⟩, _, rfl, rfl⟩, rfl⟩ _
  refine ⟨path_ecall finish trivial rfl, rfl, ?_, ?_, rfl, ?_⟩
  · rfl
  · have fit : 6 + treeCycles 9 + 5 + 1 < CYCLE_LIMIT := by decide
    simp only [ExecCost.add]
    omega
  · have lo : (finish.res.toState u).getMem 32#64 = r.1.extractLsb' 0 64 := post.raw0
    have hi : (finish.res.toState u).getMem 40#64 = r.1.extractLsb' 64 64 := post.raw1
    simp only [readOutput, Machine.Images.m167Layout, readBuffer_pk_eq_pkRoot _ r.1 lo hi]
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
