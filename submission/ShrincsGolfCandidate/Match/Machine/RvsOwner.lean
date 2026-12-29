import ShrincsGolfCandidate.Match.Machine.FtsSignAll
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Sign
open PairedVerify (Item signRounds)
open FtsSignP (getMem_frame node_frame frame_of_eq frame_sub cost_add cost_steps cost_mono
    gSlot eEnd eEnd_eq eEnd_le eEnd_succ uLog_mem nCap nOwners_cap)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
set_option maxRecDepth 8000
/-- Yukon P2 (bEX-IN-HOLE1, ours): ownerCode's 14-word epilogue (13 `ld`s + `ret`), placed in `HtSignStep.Row.hole1` at `0x4d1c..0x4334`. -/
def ownerEx : List (BitVec 32) := [
  0xff813083#32, 0xff013403#32, 0xfe813483#32, 0xfe013903#32, 0xfd813983#32, 0xfd013a03#32,
  0xfc813a83#32, 0xfc013b03#32, 0xfb813b83#32, 0xfb013c03#32, 0xfa813c83#32, 0xfa013d03#32,
  0xf9813d83#32, 0x00008067#32]
/-- Yukon P4a / S-CASH-WALK + P5a (ours): ownerCode's 5-word `bNL4` depth-decrement tail at `0x2d68..0x2d7c`, jumping to `bCLIMB` at `0x3400`. -/
def ownerNl4 : List (BitVec 32) := [
  0x000042b7#32, 0x5302b303#32, 0xfff30313#32, 0x5262b823#32, 0x6880006f#32]
/-- Yukon P4b / S-FOLD-BANK (ours): ownerCode pieces placed in `Compact.bank` hole A1 (`0x27b8..0x27dc`, 9w). -/
def ownerHoleA1 : List (BitVec 32) := [
  0x0042e703#32, 0x0062a423#32, 0x2440006f#32, 0x5182b903#32, 0x18030a63#32, 0x18038863#32,
  0x0005c937#32, 0x20090913#32, 0x1840006f#32]
def ownerHoleA2 : List (BitVec 32) := [
  0x0004b503#32, 0x0084b583#32, 0x0104b603#32, 0xfffb0293#32, 0x00567633#32, 0x00000793#32,
  0x000d0813#32, 0x01899463#32, 0x41bd0833#32, 0x01099313#32, 0x006b86b3#32, 0x00040713#32,
  0x000b0893#32, 0x514000ef#32, 0x03899063#32, 0x00acb023#32, 0x00bcb423#32, 0x00ccb823#32,
  0x41bd07b3#32, 0x000d8813#32, 0xfff00c13#32, 0xfd1ff06f#32, 0x00a93023#32, 0x00b93423#32,
  0x00c93823#32, 0x015484b3#32, 0x02090913#32, 0x00198993#32, 0xf94998e3#32, 0x000042b7#32,
  0x220b16e3#32, 0x5302b303#32, 0x5002b383#32, 0x02030063#32, 0x00038e63#32, 0x0005cab7#32,
  0x200a8a93#32, 0x200a8913#32, 0x00000993#32, 0x001a5a13#32, 0x1f10006f#32, 0x31c0206f#32,
  0x0072a623#32, 0x40e00833#32, 0x02e87833#32, 0x1350006f#32]
def ownerHoleB2 : List (BitVec 32) := [
  0x40000b93#32, 0x013a0333#32, 0x1ff37313#32, 0x00631313#32, 0x00930ab3#32, 0xf00feb6f#32,
  0x01000313#32, 0xfe6994e3#32, 0x000042b7#32, 0xf4cfe06f#32]
def ownerHoleW : List (BitVec 32) := [
  0x000ab603#32, 0x008ab683#32, 0x010ab703#32, 0x020ab783#32, 0x028ab803#32, 0x030ab883#32,
  0x01099393#32, 0x007b8533#32, 0x00040593#32, 0x898ff0ef#32, 0x08700693#32, 0x554000ef#32,
  0x00a93023#32, 0x00b93423#32, 0x00c93823#32, 0x02090913#32, 0x00198993#32, 0x000b0067#32,
  0x200b8b93#32, 0xfb5ffb6f#32, 0x040a8a93#32, 0xff499ce3#32, 0x96dff06f#32, 0x0005c4b7#32,
  0x40048493#32, 0x02000a93#32, 0x6600006f#32, 0x00000013#32]
/-- Yukon P5a (ours): `bLV0[1..29]` placed in `advanceCodeK` hole (`0x3a6c..0x3ae0`, 29w). -/
def ownerHoleC : List (BitVec 32) := [
  0x5302b303#32, 0x5002b383#32, 0x5082be03#32, 0x5102be83#32, 0x5382bf03#32, 0x00c39f93#32,
  0x01c31513#32, 0x00af8fb3#32, 0x300f8b93#32, 0x000e3503#32, 0x00331593#32, 0x00b55533#32,
  0x0ff57d13#32, 0x00001637#32, 0x00c585b3#32, 0x2405bd83#32, 0x007e4683#32, 0x006686b3#32,
  0x00569693#32, 0x00002737#32, 0x00e68cb3#32, 0x406f07b3#32, 0x00fed7b3#32, 0x0017cc13#32,
  0x00200a13#32, 0x006a1a33#32, 0x00000b13#32, 0x00000993#32, 0xce9fe06f#32]
/-- Yukon P5a (ours): `bR14[3..16] + j 0x3734` placed in `Select.body` hole (`0x34b8..0x34f4`, 15w). -/
def ownerHoleS1 : List (BitVec 32) := [
  0x00100313#32, 0x5262b823#32, 0x5262bc23#32, 0x00659493#32, 0x000503b7#32, 0x007484b3#32,
  0x01000a93#32, 0x00100b13#32, 0x2000ebb7#32, 0x300b8b93#32, 0x00068c13#32, 0x00002cb7#32,
  0x00400a13#32, 0x00000993#32, 0x2440006f#32]
/-- Yukon P5a (ours): `bR14[17..19]` placed in `Select` tail hole (`0x3734..0x3740`, 3w). -/
def ownerHoleS2 : List (BitVec 32) := [
  0x0005c937#32, 0x40090913#32, 0xa20ff06f#32]
def ownerHoleP : List (BitVec 32) := [0x00300313#32, 0x5262b823#32, 0x5262bc23#32, 0x00060493#32, 0x00459a13#32, 0x00000993#32, 0x0005c937#32, 0x40090913#32,
  0xee5ff06f#32]
def ownerR14 : List (BitVec 32) := [0x0027cd03#32, 0x000013b7#32, 0x2503bd83#32, 0x964ff06f#32]
/-- Yukon P5f (ours): `ownerCode` (`ownerMain`, 44w at `0x4ac4..0x4d54` in `Row.body` hole0) and `ownerMid2` (5w at `0x4334..0x4dbc` in `Row.body` hole1). -/
def ownerMid2 : List (BitVec 32) := [
  0x00200313#32, 0x00359393#32, 0x1ff3f393#32, 0x0065de13#32, 0x00d0006f#32]
def ownerCode : List (BitVec 32) := [
  0x00001337#32, 0x0e033303#32, 0xfe113c23#32, 0xfe813823#32, 0xfe913423#32, 0xff213023#32, 0xfd313c23#32, 0xfd413823#32,
  0xfd513423#32, 0xfd613023#32, 0xfb713c23#32, 0xfb813823#32, 0xfb913423#32, 0xfba13023#32, 0xf9b13c23#32, 0x000042b7#32,
  0x50a2b023#32, 0x50f2b423#32, 0x50d2b823#32, 0x50e2bc23#32, 0x03059393#32, 0x00730433#32, 0x00e00313#32, 0x826504e3#32,
  0x26050463#32, 0x00100313#32, 0x806514e3#32, 0x00300313#32, 0x00459393#32, 0x1ff3f393#32, 0x0085de13#32, 0x009e1e13#32,
  0x01c383b3#32, 0x0055de13#32, 0x007e7e13#32, 0x5262b823#32, 0x5262bc23#32, 0x00839393#32, 0x005e1e13#32, 0x01c383b3#32,
  0x000b04b7#32, 0x007484b3#32, 0x10000a93#32, 0xefdfe06f#32]
theorem owner_fits : ownerCode.length ≤ 44 := by decide
namespace RvsOwn
theorem code_length : ownerCode.length = 44 := rfl
abbrev pcO (i : Nat) : Word := 0x4ac4#64 + BitVec.ofNat 64 (4 * i)
abbrev oc (i n : Nat) := (ownerCode.drop i).take n
macro "own_block " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun {} (oc $i $k) (pcO $i) $k)
own_block bE0 0 24
own_block bE1 24 1
own_block bE2 25 2
own_block bE3 27 8
own_block bMIDC 35 9
shrincs_block bMID2a := symRun {} ownerMid2 0x4334#64 5
shrincs_block bR14a := symRun {} ((ownerR14.drop 0).take 4) 0x4348#64 4
shrincs_block bR14b := symRun {} ownerHoleS1 0x34b8#64 15
shrincs_block bR14c := symRun {} ownerHoleS2 0x3734#64 3
shrincs_block bR0 := symRun {} ((ownerHoleP.drop 0).take 9) 0x4d8c#64 9
shrincs_block bMS1 := symRun {} ((ownerHoleW.drop 0).take 10) 0x33a4#64 10
shrincs_block bMS2 := symRun {} ((ownerHoleW.drop 10).take 2) 0x33cc#64 2
shrincs_block bMS3 := symRun {} ((ownerHoleW.drop 12).take 6) 0x33d4#64 6
shrincs_block bD3b := symRun {} ((ownerHoleW.drop 18).take 1) 0x33ec#64 1
shrincs_block bNL1 := symRun {} ((ownerHoleW.drop 19).take 1) 0x33f0#64 1
shrincs_block bNL2 := symRun {} ((ownerHoleW.drop 20).take 2) 0x33f4#64 2
shrincs_block bNL4J := symRun {} ((ownerHoleW.drop 22).take 1) 0x33fc#64 1
shrincs_block bCLIMB := symRun {} ((ownerHoleW.drop 23).take 4) 0x3400#64 4
shrincs_block bLV0b := symRun {} ownerHoleC 0x3a6c#64 29
shrincs_block bLV0M := symRun {} ((ownerHoleA1.drop 3).take 2) 0x27c4#64 2
shrincs_block bLV1M := symRun {} ((ownerHoleA1.drop 5).take 1) 0x27cc#64 1
shrincs_block bLV2M := symRun {} ((ownerHoleA1.drop 6).take 3) 0x27d0#64 3
shrincs_block bML0 := symRun {} ((ownerHoleB2.drop 0).take 1) 0x4c90#64 1
shrincs_block bML1 := symRun {} ((ownerHoleB2.drop 1).take 5) 0x4c94#64 5
shrincs_block bML2 := symRun {} ((ownerHoleB2.drop 6).take 2) 0x4ca8#64 2
shrincs_block bMLend := symRun {} ((ownerHoleB2.drop 8).take 2) 0x4cb0#64 2
shrincs_block bCL1 := symRun {} ((ownerHoleA2.drop 0).take 8) 0x295c#64 8
shrincs_block bCL1b := symRun {} ((ownerHoleA2.drop 8).take 1) 0x297c#64 1
shrincs_block bCL2 := symRun {} ((ownerHoleA2.drop 9).take 5) 0x2980#64 5
shrincs_block bCL2b := symRun {} ((ownerHoleA2.drop 14).take 1) 0x2994#64 1
shrincs_block bCL3 := symRun {} ((ownerHoleA2.drop 15).take 7) 0x2998#64 7
shrincs_block bCLS := symRun {} ((ownerHoleA2.drop 22).take 7) 0x29b4#64 7
shrincs_block bD0a := symRun {} ((ownerHoleA2.drop 29).take 2) 0x29d0#64 2
shrincs_block bD1 := symRun {} ((ownerHoleA2.drop 31).take 3) 0x29d8#64 3
shrincs_block bD2 := symRun {} ((ownerHoleA2.drop 34).take 1) 0x29e4#64 1
shrincs_block bD3a := symRun {} ((ownerHoleA2.drop 35).take 6) 0x29e8#64 6
shrincs_block bTrEx := symRun {} ((ownerHoleA2.drop 41).take 1) 0x2a00#64 1
shrincs_block bNL4M := symRun {} ownerNl4 0x2d68#64 5
shrincs_block bEX := symRun {} ownerEx 0x4d1c#64 14
variable {im : Image} {s t : MachineState}
theorem code_sub (hc : CodeAt im 0x4ac4 ownerCode) (i k : Nat) (hk : i + k ≤ 44) :
    CodeAt im (pcO i) (oc i k) := CodeAt.sub hc i k hk
theorem blk {cfg : Config} {i k f : Nat} {r : Result} (hr : symRun cfg (oc i k) (pcO i) f = some r)
    (hc : CodeAt im 0x4ac4 ownerCode) (hk : i + k ≤ 44) (hpc : s.pc = pcO i) (ho : r.obligs s) :
    Steps im s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (code_sub hc i k hk) s hpc ho
theorem blkW {cfg : Config} {i k f : Nat} {r : Result} {pc : Word}
    (hr : symRun cfg ((ownerHoleW.drop i).take k) pc f = some r)
    (hc : CodeAt im 0x33a4 ownerHoleW) (hk : i + k ≤ 28) (heq : 0x33a4#64 + BitVec.ofNat 64 (4 * i) = pc)
    (hpc : s.pc = pc) (ho : r.obligs s) :
    Steps im s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (heq ▸ CodeAt.sub hc i k hk) s hpc ho
theorem blkP {cfg : Config} {i k f : Nat} {r : Result} {pc : Word}
    (hr : symRun cfg ((ownerHoleP.drop i).take k) pc f = some r)
    (hc : CodeAt im 0x4d8c ownerHoleP) (hk : i + k ≤ 9) (heq : 0x4d8c#64 + BitVec.ofNat 64 (4 * i) = pc)
    (hpc : s.pc = pc) (ho : r.obligs s) :
    Steps im s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (heq ▸ CodeAt.sub hc i k hk) s hpc ho
theorem blk14 {cfg : Config} {i k f : Nat} {r : Result} {pc : Word}
    (hr : symRun cfg ((ownerR14.drop i).take k) pc f = some r)
    (hc : CodeAt im 0x4348 ownerR14) (hk : i + k ≤ 4) (heq : 0x4348#64 + BitVec.ofNat 64 (4 * i) = pc)
    (hpc : s.pc = pc) (ho : r.obligs s) :
    Steps im s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (heq ▸ CodeAt.sub hc i k hk) s hpc ho
theorem blkA1 {cfg : Config} {i k f : Nat} {r : Result} {pc : Word}
    (hr : symRun cfg ((ownerHoleA1.drop i).take k) pc f = some r)
    (hc : CodeAt im 0x27b8 ownerHoleA1) (hk : i + k ≤ 9) (heq : 0x27b8#64 + BitVec.ofNat 64 (4 * i) = pc)
    (hpc : s.pc = pc) (ho : r.obligs s) :
    Steps im s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (heq ▸ CodeAt.sub hc i k hk) s hpc ho
theorem blkA2 {cfg : Config} {i k f : Nat} {r : Result} {pc : Word}
    (hr : symRun cfg ((ownerHoleA2.drop i).take k) pc f = some r)
    (hc : CodeAt im 0x295c ownerHoleA2) (hk : i + k ≤ 46) (heq : 0x295c#64 + BitVec.ofNat 64 (4 * i) = pc)
    (hpc : s.pc = pc) (ho : r.obligs s) :
    Steps im s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (heq ▸ CodeAt.sub hc i k hk) s hpc ho
theorem blkB2 {cfg : Config} {i k f : Nat} {r : Result} {pc : Word}
    (hr : symRun cfg ((ownerHoleB2.drop i).take k) pc f = some r)
    (hc : CodeAt im 0x4c90 ownerHoleB2) (hk : i + k ≤ 10) (heq : 0x4c90#64 + BitVec.ofNat 64 (4 * i) = pc)
    (hpc : s.pc = pc) (ho : r.obligs s) :
    Steps im s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (heq ▸ CodeAt.sub hc i k hk) s hpc ho
def Run (im : Image) (s : MachineState) {α : Type} (p : OracleComp HashSpec α) (K B : Nat)
    (P : MachineState → α → Prop) : Prop :=
  SimRun im s p K (fun t a c => P t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K ∧ c.blocks ≤ B)
section RunTools
variable {α β : Type} {K K' B B' : Nat}
theorem Run.mono {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} (h : Run im s p K B P)
    (hK : K ≤ K') (hB : B ≤ B') (hP : ∀ t a, P t a → Q t a) : Run im s p K' B' Q :=
  SimRun.conseq h hK fun t a c hc _ => ⟨hP t a hc.1, by omega, by omega⟩
theorem Run.ret {a : α} {P : MachineState → α → Prop} (h : P s a) : Run im s (pure a) 0 0 P :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl fun t b c hc _ => by
    obtain ⟨rfl, rfl, rfl⟩ := hc; exact ⟨h, Nat.zero_le _, le_rfl⟩
theorem Run.steps {p : OracleComp HashSpec α} {P : MachineState → α → Prop} {k c : Nat}
    (hs : Steps im s k c t) (hk : k ≤ c) (h : Run im t p K B P) : Run im s p (c + K) B P :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c' hc _ => by
    obtain ⟨c1, ⟨h1, h2, h3⟩, _, rfl⟩ := hc
    exact ⟨h1, by simp only [ExecCost.add, Nat.zero_add]; omega, by simp only [ExecCost.add, Nat.zero_add]; omega⟩
theorem Run.bind {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : Run im s p K B P) (h' : ∀ t a, P t a → Run im t (f a) K' B' Q) : Run im s (p >>= f) (K + K') (B + B') Q :=
  (SimRun.bind h (P₂ := fun _ _ _ t a c => Q t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K' ∧ c.blocks ≤ B')
    fun t a _ hc _ => h' t a hc.1).conseq le_rfl fun u b c hc _ => by
    obtain ⟨_, _, c1, c2, ⟨_, h2, h3⟩, _, ⟨h4, h5, h6⟩, _, rfl⟩ := hc
    exact ⟨h4, by simp only [ExecCost.add, Nat.mul_add]; omega, by simp only [ExecCost.add]; omega⟩
theorem Run.andThen {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} {c : Nat} (h : Run im s p K B P)
    (h' : ∀ t a, P t a → ∃ u k, k ≤ c ∧ Steps im t k c u ∧ Q u a) : Run im s p (K + c) B Q := by
  have h2 : Run im s (p >>= pure) (K + c) (B + 0) Q := Run.bind h fun t a ha => by
    obtain ⟨u, k, hk, hs, hq⟩ := h' t a ha
    exact Run.steps hs hk (Run.ret hq)
  rwa [bind_pure] at h2
theorem Run.seq {f : Nat → OracleComp HashSpec α} {n : Nat} (Inv : Nat → List α → MachineState → Prop)
    (h : ∀ i as u, i < n → as.length = i → Inv i as u → Run im u (f i) K B fun t a => Inv (i + 1) (as ++ [a]) t)
    (h0 : Inv 0 [] s) :
    Run im s (seqM f n 0) (n * K) (n * B) fun t as => as.length = n ∧ Inv n as t := by
  have key : ∀ m i as u, i + m = n → as.length = i → Inv i as u →
      Run im u (seqM f m i) (m * K) (m * B) fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t := by
    intro m
    induction m with
    | zero => intro i as u hi hl hI; obtain rfl : i = n := by omega
              simp only [Nat.zero_mul]; exact Run.ret (by simpa using ⟨hl, hI⟩)
    | succ m ih =>
      intro i as u hi hl hI
      have h1 := Run.bind (h i as u (by omega) hl hI) (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs))
        (K' := m * K) (B' := m * B) (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t a ha => by
          have h2 := Run.bind (ih (i + 1) (as ++ [a]) t (by omega) (by simp [hl]) ha) (f := fun bs => pure (a :: bs))
            (K' := 0) (B' := 0) (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t bs hb =>
              Run.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      exact h1.mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) fun _ _ h => h
  simpa using key n 0 [] s (by omega) rfl h0
theorem Run.seq_one_heavy {f : Nat → OracleComp HashSpec α} {n k D : Nat} (Inv : Nat → List α → MachineState → Prop)
    (h : ∀ i as u, i < n → as.length = i → Inv i as u →
      Run im u (f i) (K + if i = k then D else 0) B fun t a => Inv (i + 1) (as ++ [a]) t)
    (h0 : Inv 0 [] s) :
    Run im s (seqM f n 0) (n * K + D) (n * B) fun t as => as.length = n ∧ Inv n as t := by
  have key : ∀ m i as u, i + m = n → as.length = i → Inv i as u →
      Run im u (seqM f m i) (m * K + if i ≤ k ∧ k < n then D else 0) (m * B)
        fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t := by
    intro m
    induction m with
    | zero => intro i as u hi hl hI; obtain rfl : i = n := by omega
              simp only [Nat.zero_mul, Nat.zero_add]
              exact (Run.ret (by simpa using ⟨hl, hI⟩)).mono (Nat.zero_le _) le_rfl fun _ _ h => h
    | succ m ih =>
      intro i as u hi hl hI
      have h1 := Run.bind (h i as u (by omega) hl hI) (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs))
        (K' := m * K + if i + 1 ≤ k ∧ k < n then D else 0) (B' := m * B)
        (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t a ha => by
          have h2 := Run.bind (ih (i + 1) (as ++ [a]) t (by omega) (by simp [hl]) ha) (f := fun bs => pure (a :: bs))
            (K' := 0) (B' := 0) (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t bs hb =>
              Run.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      refine h1.mono ?_ (by rw [Nat.succ_mul]; omega) fun _ _ h => h
      rw [Nat.succ_mul]
      split_ifs <;> omega
  refine (key n 0 [] s (by omega) rfl h0).mono ?_ le_rfl fun t bs h => by simpa using h
  split_ifs <;> omega
end RunTools
theorem shl_nat (a k : Nat) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
theorem shr_nat {a : Nat} (k : Nat) (h : a < 2 ^ 64) : BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  have : a / 2 ^ k ≤ a := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt h, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this,
    fun h => by rw [h]⟩
theorem ne_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = !decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h ((ofNat_inj ha hb).1 e)
    simp [this, h]
theorem av8 {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)
theorem av1 {a : Nat} (h : a + 1 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 1 = true :=
  accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h) (Nat.mod_one _)
theorem mem_nat {rs : List (Nat × Nat)} (h : MemEqOutside rs s t) {a : Nat} (ha : a < 2 ^ 64)
    (hr : ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) : t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
  h _ (by rwa [bv_ofNat_toNat_of_lt ha])
def Nd (s : MachineState) (a : Nat) (nd : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = nodeLo0 nd ∧ s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 nd ∧
    s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 (nodeHiBit nd)
theorem nd_iff {a : Nat} {nd : Node} : NodeAt s (BitVec.ofNat 64 a) nd ↔ Nd s a nd := by
  simp only [NodeAt, Nd, bv_ofNat_add]
theorem Nd.frame {rs : List (Nat × Nat)} {a : Nat} {nd : Node} (h : Nd s a nd) (hm : MemEqOutside rs s t)
    (ha : a + 24 ≤ 2 ^ 64) (hr : ∀ r ∈ rs, a + 24 ≤ r.1 ∨ r.2 ≤ a) : Nd t a nd :=
  ⟨(mem_nat hm (by omega) fun r h => by have := hr r h; omega).trans h.1,
    (mem_nat hm (by omega) fun r h => by have := hr r h; omega).trans h.2.1,
    (mem_nat hm (by omega) fun r h => by have := hr r h; omega).trans h.2.2⟩
theorem store3 {k0 k1 k2 : Addr} {v0 v1 v2 : E} {a : Nat} {nd : Node}
    (ht : ∀ x, t.getMem x = memEval s [(k2, v2), (k1, v1), (k0, v0)] x)
    (ha : a + 24 ≤ 2 ^ 64) (h0 : k0.eval s = BitVec.ofNat 64 a) (h1 : k1.eval s = BitVec.ofNat 64 (a + 8))
    (h2 : k2.eval s = BitVec.ofNat 64 (a + 16))
    (e0 : v0.eval s = nodeLo0 nd) (e1 : v1.eval s = nodeLo1 nd) (e2 : v2.eval s = BitVec.ofNat 64 (nodeHiBit nd)) :
    Nd t a nd ∧ MemEqOutside [(a, a + 24)] s t := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · rw [ht]; simp only [memEval, h0, h1, h2, e0]
    rw [if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega),
      if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_true]
  · rw [ht]; simp only [memEval, h0, h1, h2, e1]
    rw [if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_true]
  · rw [ht]; simp only [memEval, h0, h1, h2, e2, if_true]
  · have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 24 → x ≠ BitVec.ofNat 64 (a + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    rw [ht]; simp only [memEval, h0, h1, h2]
    rw [if_neg (hn 16 (by omega)), if_neg (hn 8 (by omega)), if_neg (by simpa using hn 0 (by omega))]
def Fr (cl : List Reg) (rs : List (Nat × Nat)) (s t : MachineState) : Prop := RegsPreserved cl s t ∧ MemEqOutside rs s t
theorem Fr.refl (cl : List Reg) (rs : List (Nat × Nat)) (s : MachineState) : Fr cl rs s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩
def Sub (rs rs' : List (Nat × Nat)) : Prop := ∀ r ∈ rs, ∃ r' ∈ rs', r'.1 ≤ r.1 ∧ r.2 ≤ r'.2
theorem MemEqOutside.sub {rs rs' : List (Nat × Nat)} (h : MemEqOutside rs s t) (hs : Sub rs rs') :
    MemEqOutside rs' s t :=
  h.mono fun a ha r hr' => by obtain ⟨r', h1, h2, h3⟩ := hs r hr'; have := ha r' h1; omega
theorem Fr.weaken {cl cl' : List Reg} {rs rs' : List (Nat × Nat)} (h : Fr cl rs s t) (hc : ∀ r ∈ cl, r ∈ cl')
    (hr : Sub rs rs') : Fr cl' rs' s t :=
  ⟨h.1.mono hc, MemEqOutside.sub h.2 hr⟩
theorem Fr.trans {u : MachineState} {cl : List Reg} {rs : List (Nat × Nat)} (h : Fr cl rs s t) (h' : Fr cl rs t u) :
    Fr cl rs s u :=
  ⟨h.1.trans h'.1 (fun _ h => h) fun _ h => h, h.2.trans h'.2⟩
theorem frR {r : Result} {cl : List Reg} (h : regFilePreserved cl r.st.regs = true) (hm : r.st.mem = [])
    (rs : List (Nat × Nat)) : Fr cl rs s (r.toState s) :=
  ⟨SymState.regsPreserved h s _, fun a _ => SymState.memEq_of_nil hm s _ a⟩
def Arr (s : MachineState) (A n : Nat) (g : Nat → Node) : Prop := ∀ j < n, Nd s (A + 32 * j) (g j)
theorem getD_push {α : Type} (as : List α) (a d : α) (j : Nat) :
    (as ++ [a]).getD j d = if j < as.length then as.getD j d else if j = as.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · simp [h2]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl
theorem Arr.frame {A n : Nat} {g : Nat → Node} {rs : List (Nat × Nat)} (h : Arr s A n g) (hm : MemEqOutside rs s t)
    (hA : A + 32 * n ≤ 2 ^ 64) (hr : ∀ r ∈ rs, A + 32 * n ≤ r.1 ∨ r.2 ≤ A) : Arr t A n g :=
  fun j hj => (h j hj).frame hm (by omega) fun r h' => by have := hr r h'; omega
open Lean.Parser.Tactic in
macro "ev " "[" xs:simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval,
    E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, $xs,*])
abbrev hbR : Nat × Nat := (0x1000, 0x1060)
def flagOf (r d : Nat) : Nat := if r = 14 ∧ d = 2 then 1 else 0
theorem chainCall (hch : CodeAt im 0x2ea4 CODE_run_chain) (hpc : s.pc = 0x2ea4#64) {R : Word}
    (hR : s.getReg .x1 &&& ~~~1#64 = R) (pos r ow d j st n : Nat) (nd : Node)
    (hb : st + n < 128) (h : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d 0 0)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h15 : s.getReg .x15 = BitVec.ofNat 64 st)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 n) (h17 : s.getReg .x17 = BitVec.ofNat 64 (flagOf r d)) :
    Run im s (ftsChainM pos r ow d j st n nd) (26 + 21 * n) n fun t x =>
      t.pc = R ∧ NodeRegs t .x10 .x11 .x12 x ∧ Fr callerClob [hbR] s t := by
  rw [← chainIdeal_eq_ftsChainM]
  refine (runChain_spec hch s hpc KIND_BGS_GUARD r j d (bgsWord1 pos 0 ow) st n _ nd hb h.1 h.2.1 h.2.2 h13 h14 h15 h16
    (by rw [h17, flagOf]; by_cases hh : r = 14 ∧ d = 2 <;> simp [hh])).conseq (by omega) ?_
  rintro t x c ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ _
  exact ⟨⟨h1.trans hR, ⟨h2, h3, h4⟩, h5.mono (by decide), h6⟩, by rw [h9]; nlinarith, h9.le⟩
theorem mergeCall (hm : CodeAt im 0x2460 CODE_hash_merge_m) (hpc : s.pc = 0x2460#64) {R : Word}
    (hR : s.getReg .x1 &&& ~~~1#64 = R) (kind r w j d : Nat) (a b : Node)
    (h10 : s.getReg .x10 = packHdr0 0 kind r j d 0 0) (h11 : s.getReg .x11 = BitVec.ofNat 64 w)
    (ha : NodeRegs s .x12 .x13 .x14 a) (hb : NodeRegs s .x15 .x16 .x17 b) :
    Run im s (hQuery (wireCircuit 1 le_rfl kind r w j d 0 [a, b])) 20 1 fun t x =>
      t.pc = R ∧ HoutAt t x ∧ Fr callerClob [hbR] s t := by
  refine (hashMergeN_spec hm s hpc kind r w j d 0 a b h10 h11 ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2).conseq le_rfl ?_
  rintro t x c ⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩ _
  refine ⟨⟨h1.trans hR, fun i hi => ?_, h6.mono (by decide), h7⟩, by simp only; omega, le_rfl⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [h2, h3, h4, h5]
theorem c1Call (hn : CodeAt im 0x3924 CODE_hout_node_c1) (hpc : s.pc = 0x3924#64) {R : Word}
    (hR : s.getReg .x1 &&& ~~~1#64 = R) {x : BitVec 256} (h13 : s.getReg .x13 = 135#64) (h : HoutAt s x) :
    ∃ t, Steps im s 12 15 t ∧ t.pc = R ∧ NodeRegs t .x10 .x11 .x12 (chainNodeOf x) ∧ Fr callerClob [] s t := by
  obtain ⟨t, h0, h1, h2, h3, h4, h5, h6⟩ :=
    houtNodeChain_spec hn s hpc x h13 (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))
  exact ⟨t, h0, h1.trans hR, ⟨h2, h3, h4⟩, h5.mono (by decide), fun a _ => h6 a⟩
theorem chain_add (pos r ow d j : Nat) : ∀ a st b nd, ftsChainM pos r ow d j st (a + b) nd =
    ftsChainM pos r ow d j st a nd >>= ftsChainM pos r ow d j (st + a) b
  | 0, st, b, nd => by simp [ftsChainM]
  | a + 1, st, b, nd => by
    rw [show a + 1 + b = a + b + 1 by omega]
    simp only [ftsChainM, bind_assoc]
    refine bind_congr fun x => ?_
    rw [chain_add pos r ow d j a (st + 1) b, show st + 1 + a = st + (a + 1) by omega]
/-! ### Values that only the ideal computation returns -/
/-! ### Values that only the ideal computation returns -/
theorem query_inj {α : Type} {q q' : Query} {g g' : BitVec 256 → OracleComp HashSpec α}
    (h : (hQuery q >>= g) = (hQuery q' >>= g')) : q = q' ∧ g = g' := by
  have h' : (PFunctor.FreeM.liftBind q g : OracleComp HashSpec α) = PFunctor.FreeM.liftBind q' g' := h
  cases h'; exact ⟨rfl, rfl⟩
theorem simQ_inv {β : Type} {R : Execution → β → Nat → Nat → Prop} {E : OracleComp HashSpec Execution} {q : Query}
    {g : BitVec 256 → OracleComp HashSpec β} (h : ExecSim R E (hQuery q >>= g)) :
    ∃ f, E = (hQuery q >>= f) ∧ ∀ a, ExecSim (fun e b blks calls => R e b (q.blocks + blks) (1 + calls)) (f a) (g a) := by
  generalize hI : (hQuery q >>= g) = I at h
  cases h with
  | pure _ =>
    have h' : (PFunctor.FreeM.liftBind q g : OracleComp HashSpec β) = PFunctor.FreeM.pure _ := hI
    cases h'
  | query_bind h =>
    obtain ⟨rfl, rfl⟩ := query_inj hI
    exact ⟨_, rfl, h⟩
theorem sim_ghost {X β : Type} [Inhabited X] (p : OracleComp HashSpec X) (G : X → X → OracleComp HashSpec β) :
    ∀ (R : Execution → β → Nat → Nat → Prop) (E : OracleComp HashSpec Execution),
      (∀ y, ExecSim R E (p >>= fun x => G x y)) → ExecSim R E (p >>= fun x => G x x) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro R E h; exact h a
  | query_bind q k ih =>
    intro R E h
    obtain ⟨f, rfl, _⟩ := simQ_inv (g := fun u => k u >>= fun x => G x default) (h default)
    refine ExecSim.query_bind (g := fun u => k u >>= fun x => G x x) fun a => ih a _ _ fun y => ?_
    obtain ⟨f', hf, h'⟩ := simQ_inv (g := fun u => k u >>= fun x => G x y) (h y)
    obtain ⟨_, rfl⟩ := query_inj hf
    exact h' a
theorem run_ghost {X α : Type} [Inhabited X] {image : Image} {s : MachineState} {p : OracleComp HashSpec X} {g : X → OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} (h : SimRun image s (p >>= g) m P) :
    SimRun image s (p >>= fun x => g x >>= fun a => pure (a, x)) m (fun t b c => P t b.1 c) := by
  classical
  obtain ⟨I, hI⟩ : ∃ I, I = (p >>= fun x => g x >>= fun a => pure (a, x)) := ⟨_, rfl⟩
  have ex : ∀ a, Out (p >>= g) a → ∃ x, Out I (a, x) := fun a ha => ha (fun a => ∃ x, Out I (a, x)) <|
    (Out.all p).bind fun x hx => (Out.all (g x)).mono fun a ha => ⟨x, hI ▸ hx.bind (ha.bind (Out.pure _))⟩
  obtain ⟨f, hf1, hf2⟩ : ∃ f : α → X → X, (∀ a y, Out (p >>= g) a → Out I (a, f a y)) ∧ ∀ a y, Out I (a, y) → f a y = y :=
    ⟨fun a y => if Out I (a, y) then y else if h : ∃ x, Out I (a, x) then h.choose else y, fun a y ha => by
      dsimp only; split_ifs with h1 h2
      · exact h1
      · exact h2.choose_spec
      · exact absurd (ex a ha) h2, fun a y h => if_pos h⟩
  refine ⟨?_,?_⟩
  · intro Q z
    rw [← hI] at z
    exact h.1 Q fun t a c hp l => z t (a,f a default) c ⟨hp.1,hf1 a default hp.2⟩ l
  intro fuel hfuel β cont R hcont
  rw [← hI] at hcont ⊢
  rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all I).mono fun b hb => by rw [hf2 b.1 b.2 hb]), hI]
  have := sim_ghost p (fun x y => g x >>= fun a => cont (a, f a y)) R (Riscv.execute image fuel s) fun y => by
    have := h.2 fuel hfuel (fun a => cont (a, f a y)) R fun t a c hp hc => hcont t (a, f a y) c ⟨hp.1, hf1 a y hp.2⟩ hc
    simpa only [bind_assoc] using this
  simpa only [bind_assoc, pure_bind] using this
theorem chain_full {U pos r ow d j e : Nat} {nd : Node} {K B : Nat} {P : MachineState → Node → Prop}
    (he : e ≤ CodeW.capAt U ow r d) (h : Run im s (ftsChainM pos r ow d j 0 (CodeW.capAt U ow r d) nd) K B P) :
    Run im s (ftsChainSaveM U pos r ow d j e nd) K B fun t b => P t b.1 := by
  have e1 := chain_add pos r ow d j (CodeW.capAt U ow r d - e) 0 e nd
  rw [Nat.sub_add_cancel he, Nat.zero_add] at e1
  rw [e1] at h
  exact run_ghost h
structure CL where
  (U pos r ow d : Nat) (ds : List Nat) (inp st n out sib slot : Nat) (g : Nat → Node)
namespace CL
def cap (c : CL) : Nat := CodeW.capAt c.U c.ow c.r c.d
def e (c : CL) : Nat := c.ds.getD c.d 0
def flag (c : CL) : Nat := flagOf c.r c.d
def hdr (c : CL) : Nat := 0x300 + c.r * 4096 + c.d * 2 ^ 28
def w1 (c : CL) : Nat := bgsWord1 c.pos 0 c.ow
def wr (c : CL) : List (Nat × Nat) :=
  [hbR, (c.out, c.out + 32 * c.n), if c.sib < c.n then (c.slot, c.slot + 24) else (0, 0)]
end CL
def hiOf (f : Nat) (x : Word) : Word := if f = 1 then 0 else x
theorem mask_hi {f : Nat} (hf : f ≤ 1) (x : Word) : x &&& (BitVec.ofNat 64 f + 18446744073709551615#64) = hiOf f x := by
  rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl
  · simp only [hiOf, show (0 : Nat) ≠ 1 by decide, if_false]
    rw [show BitVec.ofNat 64 0 + 18446744073709551615#64 = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
  · simp only [hiOf, if_true]
    rw [show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.and_zero]; rfl
theorem flag_le (r d : Nat) : flagOf r d ≤ 1 := by unfold flagOf; split <;> omega
theorem hdr_eq {k r j d : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) (hd : d < 32) :
    BitVec.ofNat 64 (k * 256 + r * 4096 + d * 2 ^ 28) + BitVec.ofNat 64 j <<< 16 = packHdr0 0 k r j d 0 0 := by
  rw [shl_nat, bv_ofNat_add]
  unfold packHdr0
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hd]
  congr 1; omega
theorem mul8 {a b : Nat} (h : a % 8 = 0) : (a * b) % 8 = 0 := by rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]
structure CL.Ok (c : CL) : Prop where
  r : c.r < 15
  d : c.d < 4
  n : c.n ≤ 16
  e : c.e ≤ c.cap
  cap : c.cap ≤ 17
  in8 : c.inp % 8 = 0
  st8 : c.st % 8 = 0
  inB : c.inp + c.st * c.n + 24 ≤ 0x1000000
  out8 : c.out % 8 = 0
  outB : c.out + 32 * c.n ≤ 0x1000000
  sl8 : c.slot % 8 = 0
  slB : c.slot + 24 ≤ 0x1000000
  hbi : 0x1060 ≤ c.inp
  hbo : 0x1060 ≤ c.out
  hbs : 0x1060 ≤ c.slot
  io : c.inp + c.st * c.n + 24 ≤ c.out ∨ c.out + 32 * c.n ≤ c.inp
  is : c.inp + c.st * c.n + 24 ≤ c.slot ∨ c.slot + 24 ≤ c.inp
  os : c.out + 32 * c.n ≤ c.slot ∨ c.slot + 24 ≤ c.out
  sib : c.sib < 2 ^ 64
  w1 : c.w1 < 2 ^ 64
def InAt (s : MachineState) (c : CL) : Prop :=
  ∀ j < c.n, s.getMem (BitVec.ofNat 64 (c.inp + c.st * j)) = nodeLo0 (c.g j) ∧
    s.getMem (BitVec.ofNat 64 (c.inp + c.st * j + 8)) = nodeLo1 (c.g j) ∧
    hiOf c.flag (s.getMem (BitVec.ofNat 64 (c.inp + c.st * j + 16))) = BitVec.ofNat 64 (nodeHiBit (c.g j))
structure CL.Regs (c : CL) (s : MachineState) (j : Nat) : Prop where
  x8 : s.getReg .x8 = W c.w1
  x9 : s.getReg .x9 = W (c.inp + c.st * j)
  x18 : s.getReg .x18 = W (c.out + 32 * j)
  x19 : s.getReg .x19 = W j
  x20 : s.getReg .x20 = W c.n
  x21 : s.getReg .x21 = W c.st
  x22 : s.getReg .x22 = W c.flag
  x23 : s.getReg .x23 = W c.hdr
  x24 : s.getReg .x24 = if j ≤ c.sib then W c.sib else -1#64
  x25 : s.getReg .x25 = W c.slot
  x26 : s.getReg .x26 = W c.cap
  x27 : s.getReg .x27 = W c.e
theorem CL.Regs.keep {c : CL} {j : Nat} (h : c.Regs s j) {cl : List Reg} (hp : RegsPreserved cl s t)
    (hc : ∀ r ∈ cl, r ∉ [.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]) : c.Regs t j := by
  have k : ∀ r ∈ [Reg.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27], t.getReg r = s.getReg r :=
    fun r hr => hp r fun h => hc r h hr
  exact ⟨(k _ (by simp)).trans h.x8, (k _ (by simp)).trans h.x9, (k _ (by simp)).trans h.x18, (k _ (by simp)).trans h.x19,
    (k _ (by simp)).trans h.x20, (k _ (by simp)).trans h.x21, (k _ (by simp)).trans h.x22, (k _ (by simp)).trans h.x23,
    (k _ (by simp)).trans h.x24, (k _ (by simp)).trans h.x25, (k _ (by simp)).trans h.x26, (k _ (by simp)).trans h.x27⟩
structure CL.Inv (c : CL) (s0 : MachineState) (j : Nat) (as : List (Node × Node)) (u : MachineState) : Prop where
  pc : u.pc = if j < c.n then 0x295c#64 else 0x29d0#64
  regs : c.Regs u j
  keep : RegsPreserved allClob s0 u
  mem : MemEqOutside c.wr s0 u
  arr : Arr u c.out j fun k => (as.getD k (0, 0)).1
  edge : c.sib < j → Nd u c.slot (as.getD c.sib (0, 0)).2
theorem InAt.frame {c : CL} (ok : c.Ok) (h : InAt s c) (hm : MemEqOutside c.wr s t) : InAt t c := by
  intro j hj
  have hm' : c.st * j ≤ c.st * c.n := Nat.mul_le_mul_left _ hj.le
  have hio := ok.io; have his := ok.is; have := ok.hbi; have := ok.inB
  have q : ∀ k ≤ 16, t.getMem (BitVec.ofNat 64 (c.inp + c.st * j + k)) = s.getMem (BitVec.ofNat 64 (c.inp + c.st * j + k)) :=
    fun k hk => mem_nat hm (by omega) fun r hr => by
      simp only [CL.wr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · right; simp only; omega
      · simp only; omega
      · split <;> simp only <;> omega
  obtain ⟨a, b, d⟩ := h j hj
  refine ⟨(q 0 (by omega)).trans a, (q 8 (by omega)).trans b, ?_⟩
  rw [q 16 (by omega)]; exact d
theorem cl1_run (hA2 : CodeAt im 0x295c ownerHoleA2) {c : CL} (ok : c.Ok) {j : Nat} (hj : j < c.n) (hpc : s.pc = 0x295c#64)
    (rg : c.Regs s j) (hin : InAt s c) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = (if j = c.sib then 0x297c#64 else 0x2980#64) ∧ NodeRegs t .x10 .x11 .x12 (c.g j) ∧
      t.getReg .x15 = W 0 ∧ t.getReg .x16 = W c.cap ∧ Fr callerClob [] s t := by
  have hm' : c.st * j ≤ c.st * c.n := Nat.mul_le_mul_left _ hj.le
  have h8 := mul8 (b := j) ok.st8; have := ok.in8; have := ok.inB; have := ok.n
  obtain ⟨a, b, d⟩ := hin j hj
  refine ⟨bCL1.res.toState s, blkA2 bCL1 hA2 (by decide) rfl hpc ?_, ?_, ⟨?_, ?_, ?_⟩, rfl, ?_, frR rfl rfl _⟩
  · ev [bCL1.res, rg.x9, bv_ofNat_add]
    exact ⟨av8 (by omega) (by omega), av8 (by omega) (by omega), av8 (by omega) (by omega)⟩
  · ev [bCL1.res, rg.x19, rg.x24]
    by_cases h : j = c.sib
    · subst h; simp
    · simp only [if_neg h]
      by_cases hle : j ≤ c.sib
      · rw [if_pos hle, ne_nat (show j < 2 ^ 64 by omega) ok.sib]; simp [h]
      · rw [if_neg hle, show (-1#64 : Word) = W (2 ^ 64 - 1) from rfl, ne_nat (show j < 2 ^ 64 by omega) (by decide)]
        simp; omega
  · ev [bCL1.res, rg.x9]; exact a
  · ev [bCL1.res, rg.x9, bv_ofNat_add]; exact b
  · ev [bCL1.res, rg.x9, rg.x22]
    rw [bv_ofNat_add, mask_hi (f := c.flag) (flag_le _ _)]; exact d
  · ev [bCL1.res, rg.x26]
theorem cl1b_run (hA2 : CodeAt im 0x295c ownerHoleA2) {c : CL} (ok : c.Ok) (hpc : s.pc = 0x297c#64)
    (h26 : s.getReg .x26 = W c.cap) (h27 : s.getReg .x27 = W c.e) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = 0x2980#64 ∧ t.getReg .x16 = W (c.cap - c.e) ∧ Fr [.x16] [] s t := by
  have := ok.e; have := ok.cap
  exact ⟨bCL1b.res.toState s, blkA2 bCL1b hA2 (by decide) rfl hpc trivial, rfl,
    by ev [bCL1b.res, h26, h27]; exact bv_ofNat_sub (by omega) (by omega), frR rfl rfl _⟩
theorem cl2_run (hA2 : CodeAt im 0x295c ownerHoleA2) {c : CL} (ok : c.Ok) {j : Nat} (hj : j < c.n) (hpc : s.pc = 0x2980#64)
    (h8 : s.getReg .x8 = W c.w1) (h19 : s.getReg .x19 = W j) (h22 : s.getReg .x22 = W c.flag) (h23 : s.getReg .x23 = W c.hdr) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = 0x2ea4#64 ∧ t.getReg .x1 &&& ~~~1#64 = 0x2994#64 ∧
      t.getReg .x13 = packHdr0 0 KIND_BGS_GUARD c.r j c.d 0 0 ∧ t.getReg .x14 = W c.w1 ∧
      t.getReg .x17 = W (flagOf c.r c.d) ∧ Fr [.x1, .x6, .x13, .x14, .x17] [] s t := by
  have := ok.r; have := ok.d; have := ok.n
  refine ⟨bCL2.res.toState s, blkA2 bCL2 hA2 (by decide) rfl hpc trivial, rfl, by ev [bCL2.res]; decide, ?_, ?_, ?_, frR rfl rfl _⟩
  · ev [bCL2.res, h23, h19]
    exact hdr_eq (k := 3) (by decide) (by omega) (by omega) (by omega)
  · ev [bCL2.res, h8]
  · ev [bCL2.res, h22]; rfl
theorem cl2b_run (hA2 : CodeAt im 0x295c ownerHoleA2) (hpc : s.pc = 0x2994#64) {j : Nat} (hj : j < 2 ^ 64 - 1)
    (h19 : s.getReg .x19 = W j) (h24 : s.getReg .x24 = W j ∨ s.getReg .x24 ≠ W j) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x24 = W j then 0x2998#64 else 0x29b4#64) ∧ Fr [] [] s t := by
  refine ⟨bCL2b.res.toState s, blkA2 bCL2b hA2 (by decide) rfl hpc trivial, ?_, frR rfl rfl _⟩
  ev [bCL2b.res, h19]
  by_cases h : s.getReg .x24 = W j
  · simp [h]
  · have hne : (W j != s.getReg .x24) = true := bne_iff_ne.mpr (Ne.symm h)
    simp [h, hne]
theorem cl3_run (hA2 : CodeAt im 0x295c ownerHoleA2) {c : CL} (ok : c.Ok) (hpc : s.pc = 0x2998#64)
    (h25 : s.getReg .x25 = W c.slot) (h26 : s.getReg .x26 = W c.cap) (h27 : s.getReg .x27 = W c.e)
    {nd : Node} (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x2980#64 ∧ NodeRegs t .x10 .x11 .x12 nd ∧
      t.getReg .x15 = W (c.cap - c.e) ∧ t.getReg .x16 = W c.e ∧ t.getReg .x24 = -1#64 ∧
      Nd t c.slot nd ∧ Fr [.x15, .x16, .x24] [(c.slot, c.slot + 24)] s t := by
  have := ok.e; have := ok.cap; have := ok.sl8; have := ok.slB
  have hm : ∀ x, (bCL3.res.toState s).getMem x = memEval s bCL3.res.st.mem x := fun _ => rfl
  obtain ⟨nd3, m3⟩ := store3 (t := bCL3.res.toState s) (a := c.slot) (nd := nd) hm (by omega)
    (by ev [h25, BitVec.add_zero]) (by ev [h25, bv_ofNat_add]) (by ev [h25, bv_ofNat_add])
    (by ev [hn.1]) (by ev [hn.2.1]) (by ev [hn.2.2])
  refine ⟨bCL3.res.toState s, blkA2 bCL3 hA2 (by decide) rfl hpc ?_, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_, rfl, nd3,
    ⟨SymState.regsPreserved rfl s _, m3⟩⟩
  · ev [bCL3.res, h25, bv_ofNat_add]
    exact ⟨av8 (by omega) (by omega), av8 (by omega) (by omega), av8 (by omega) (by omega)⟩
  · ev [bCL3.res, hn.1]
  · ev [bCL3.res, hn.2.1]
  · ev [bCL3.res, hn.2.2]
  · ev [bCL3.res, h26, h27]; exact bv_ofNat_sub (by omega) (by omega)
  · ev [bCL3.res, h27]
theorem cls_run (hA2 : CodeAt im 0x295c ownerHoleA2) {c : CL} (ok : c.Ok) {j : Nat} (hj : j < c.n) (hpc : s.pc = 0x29b4#64)
    (h8 : s.getReg .x8 = W c.w1) (h9 : s.getReg .x9 = W (c.inp + c.st * j))
    (h18 : s.getReg .x18 = W (c.out + 32 * j)) (h19 : s.getReg .x19 = W j)
    (h20 : s.getReg .x20 = W c.n) (h21 : s.getReg .x21 = W c.st)
    (h22 : s.getReg .x22 = W c.flag) (h23 : s.getReg .x23 = W c.hdr)
    (h24 : s.getReg .x24 = if j + 1 ≤ c.sib then W c.sib else -1#64)
    (h25 : s.getReg .x25 = W c.slot) (h26 : s.getReg .x26 = W c.cap) (h27 : s.getReg .x27 = W c.e)
    {nd : Node} (hn : NodeRegs s .x10 .x11 .x12 nd) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = (if j + 1 < c.n then 0x295c#64 else 0x29d0#64) ∧ c.Regs t (j + 1) ∧
      Nd t (c.out + 32 * j) nd ∧ Fr [.x9, .x18, .x19] [(c.out + 32 * j, c.out + 32 * j + 24)] s t := by
  have := ok.out8; have := ok.outB; have := ok.n
  have hm : ∀ x, (bCLS.res.toState s).getMem x = memEval s bCLS.res.st.mem x := fun _ => rfl
  obtain ⟨nd3, m3⟩ := store3 (t := bCLS.res.toState s) (a := c.out + 32 * j) (nd := nd) hm (by omega)
    (by ev [h18, BitVec.add_zero]) (by ev [h18, bv_ofNat_add]) (by ev [h18, bv_ofNat_add])
    (by ev [hn.1]) (by ev [hn.2.1]) (by ev [hn.2.2])
  have kp : RegsPreserved [.x9, .x18, .x19] s (bCLS.res.toState s) := SymState.regsPreserved rfl s _
  refine ⟨bCLS.res.toState s, blkA2 bCLS hA2 (by decide) rfl hpc ?_, ?_, ?_, nd3, ⟨kp, m3⟩⟩
  · ev [bCLS.res, h18, bv_ofNat_add]
    exact ⟨av8 (by omega) (by omega), av8 (by omega) (by omega), av8 (by omega) (by omega)⟩
  · ev [bCLS.res, h19, h20, bv_ofNat_add, ne_nat (show j + 1 < 2 ^ 64 by omega) (show c.n < 2 ^ 64 by omega)]
    by_cases h : j + 1 = c.n
    · simp [h]
    · have : j + 1 < c.n := by omega
      simp [h, this]
  · refine ⟨(kp _ (by decide)).trans h8, ?_, ?_, ?_, (kp _ (by decide)).trans h20,
      (kp _ (by decide)).trans h21, (kp _ (by decide)).trans h22, (kp _ (by decide)).trans h23,
      (kp _ (by decide)).trans h24, (kp _ (by decide)).trans h25, (kp _ (by decide)).trans h26,
      (kp _ (by decide)).trans h27⟩
    · ev [bCLS.res, h9, h21, bv_ofNat_add]; congr 1; rw [Nat.mul_succ]; omega
    · ev [bCLS.res, h18, bv_ofNat_add]; congr 1
    · ev [bCLS.res, h19, bv_ofNat_add]
theorem Arr.push {A n : Nat} {g : Nat → Node} {nd : Node} {rs : List (Nat × Nat)}
    (h : Arr s A n g) (hA : A + 32 * (n + 1) ≤ 2 ^ 64) (hnd : Nd t (A + 32 * n) nd)
    (hm : MemEqOutside rs s t) (hr : ∀ r ∈ rs, A + 32 * n ≤ r.1 ∨ r.2 ≤ A) :
    Arr t A (n + 1) fun j => if j < n then g j else if j = n then nd else 0 := by
  intro j hj; dsimp only
  by_cases hlt : j < n
  · rw [if_pos hlt]
    exact (h j hlt).frame hm (by omega) fun r h' => by have := hr r h'; omega
  · obtain rfl : j = n := by omega
    rw [if_neg hlt, if_pos rfl]; exact hnd
theorem Sub.refl (rs : List (Nat × Nat)) : Sub rs rs := fun r h => ⟨r, h, le_rfl, le_rfl⟩
set_option maxHeartbeats 800000 in
theorem cl_one (hA2 : CodeAt im 0x295c ownerHoleA2) (hch : CodeAt im 0x2ea4 CODE_run_chain) {c : CL} (ok : c.Ok) {s0 u : MachineState} {j : Nat}
    {as : List (Node × Node)} (hj : j < c.n) (hl : as.length = j) (hin : InAt s0 c) (hI : c.Inv s0 j as u) :
    Run im u (ftsChainSaveM c.U c.pos c.r c.ow c.d j c.e (c.g j)) ((47 + 21 * c.cap) + if j = c.sib then 40 else 0) c.cap
      fun t b => c.Inv s0 (j + 1) (as ++ [b]) t := by
  have hupc : u.pc = 0x295c#64 := by rw [hI.pc, if_pos hj]
  have hcap := ok.cap; have he := ok.e; have hout := ok.outB; have hbo := ok.hbo
  have hos := ok.os; have hbs := ok.hbs; have hsl := ok.slB; have hn := ok.n
  obtain ⟨t1, s1, p1, n1, x15_1, x16_1, f1⟩ := cl1_run hA2 ok hj hupc hI.regs (hin.frame ok hI.mem)
  have rg1 : c.Regs t1 j := hI.regs.keep f1.1 (by decide)
  have hcl_all : ∀ r ∈ callerClob, r ∈ allClob := by decide
  have hcls_all : ∀ r ∈ [Reg.x9, .x18, .x19], r ∈ allClob := by decide
  have hhb_sub : Sub [hbR] c.wr := by simp [Sub, CL.wr]
  have hout_sub : Sub [(c.out + 32 * j, c.out + 32 * j + 24)] c.wr := by
    intro r hr; rw [List.mem_singleton.1 hr]
    exact ⟨(c.out, c.out + 32 * c.n), by simp [CL.wr], by omega, by omega⟩
  have hfinish : ∀ {t5 : MachineState} {b : Node × Node},
      t5.pc = 0x29b4#64 →
      t5.getReg .x8 = W c.w1 → t5.getReg .x9 = W (c.inp + c.st * j) →
      t5.getReg .x18 = W (c.out + 32 * j) → t5.getReg .x19 = W j →
      t5.getReg .x20 = W c.n → t5.getReg .x21 = W c.st →
      t5.getReg .x22 = W c.flag → t5.getReg .x23 = W c.hdr →
      t5.getReg .x24 = (if j + 1 ≤ c.sib then W c.sib else -1#64) →
      t5.getReg .x25 = W c.slot → t5.getReg .x26 = W c.cap → t5.getReg .x27 = W c.e →
      NodeRegs t5 .x10 .x11 .x12 b.1 →
      Fr allClob c.wr u t5 →
      Arr t5 c.out j (fun k => (as.getD k (0, 0)).1) →
      (c.sib < j + 1 → Nd t5 c.slot ((as ++ [b]).getD c.sib (0, 0)).2) →
      ∃ t6, Steps im t5 7 7 t6 ∧ c.Inv s0 (j + 1) (as ++ [b]) t6 := by
    intro t5 b p5 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 n5 f5 arr5 ed5
    obtain ⟨t6, s6, p6, rg6, nd6, f6⟩ := cls_run hA2 ok hj p5 r8 r9 r18 r19 r20 r21 r22 r23 r24 r25 r26 r27 n5
    refine ⟨t6, s6, p6, rg6, hI.keep.trans (f5.1.trans (f6.1.mono hcls_all) (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
      hI.mem.trans (f5.2.trans (MemEqOutside.sub f6.2 hout_sub)), ?_, ?_⟩
    · have hpush := arr5.push (by omega) nd6 f6.2 (by intro r hr; rw [List.mem_singleton.1 hr]; omega)
      intro k hk; dsimp only
      have := hpush k hk; dsimp only at this
      rw [getD_push, hl]
      by_cases hlt : k < j
      · rw [if_pos hlt] at this ⊢; exact this
      · obtain rfl : k = j := by omega
        rw [if_neg hlt, if_pos rfl] at this ⊢; exact this
    · intro hs
      exact (ed5 hs).frame f6.2 (by omega) (by intro r hr; rw [List.mem_singleton.1 hr]; omega)
  by_cases hsib : j = c.sib
  · rw [if_pos hsib] at p1 ⊢
    have hsl_sub : Sub [(c.slot, c.slot + 24)] c.wr := by
      intro r hr; rw [List.mem_singleton.1 hr]
      exact ⟨(c.slot, c.slot + 24), by simp [CL.wr, show c.sib < c.n by omega], le_rfl, le_rfl⟩
    obtain ⟨t1b, s1b, p1b, x16_1b, f1b⟩ := cl1b_run hA2 ok p1 rg1.x26 rg1.x27
    have rg1b := rg1.keep f1b.1 (by decide)
    obtain ⟨t2, s2, p2, ra2, x13_2, x14_2, x17_2, f2⟩ := cl2_run hA2 ok hj p1b rg1b.x8 rg1b.x19 rg1b.x22 rg1b.x23
    have rg2 := rg1b.keep f2.1 (by decide)
    have n2 : NodeRegs t2 .x10 .x11 .x12 (c.g j) :=
      ⟨(f2.1 _ (by decide)).trans ((f1b.1 _ (by decide)).trans n1.1),
       (f2.1 _ (by decide)).trans ((f1b.1 _ (by decide)).trans n1.2.1),
       (f2.1 _ (by decide)).trans ((f1b.1 _ (by decide)).trans n1.2.2)⟩
    have c1 := chainCall hch p2 ra2 c.pos c.r c.ow c.d j 0 (c.cap - c.e) (c.g j) (by omega) n2
      x13_2 x14_2 ((f2.1 _ (by decide)).trans ((f1b.1 _ (by decide)).trans x15_1))
      ((f2.1 _ (by decide)).trans x16_1b) x17_2
    unfold ftsChainSaveM
    change Run im u (ftsChainM c.pos c.r c.ow c.d j 0 (c.cap - c.e) (c.g j) >>= fun mid =>
        ftsChainM c.pos c.r c.ow c.d j (c.cap - c.e) c.e mid >>= fun fin => pure (fin, mid)) _ _ _
    refine (Run.steps ((s1.trans s1b).trans s2) le_rfl (Run.bind c1 (K' := 1 + 7 + 5 + (26 + 21 * c.e) + 1 + 7) (B' := c.e + 0)
      fun t3 mid ⟨p3, n3, f3⟩ => ?_)).mono (by omega) (by omega) fun _ _ h => h
    have rg3 := rg2.keep f3.1 (by decide)
    have h24_3 : t3.getReg .x24 = W j := by rw [rg3.x24, if_pos (by omega), hsib]
    obtain ⟨t3b, s3b, p3b, f3b⟩ := cl2b_run hA2 p3 (by omega) rg3.x19 (Or.inl h24_3)
    rw [if_pos h24_3] at p3b
    have rg3b := rg3.keep f3b.1 (by decide)
    have n3b : NodeRegs t3b .x10 .x11 .x12 mid :=
      ⟨(f3b.1 _ (by simp)).trans n3.1, (f3b.1 _ (by simp)).trans n3.2.1, (f3b.1 _ (by simp)).trans n3.2.2⟩
    obtain ⟨t4, s4, p4, n4, x15_4, x16_4, x24_4, nd4, f4⟩ := cl3_run hA2 ok p3b rg3b.x25 rg3b.x26 rg3b.x27 n3b
    have kp4 : ∀ r, r ∉ [Reg.x15, .x16, .x24] → t4.getReg r = t3b.getReg r := f4.1
    obtain ⟨t4b, s4b, p4b, ra4b, x13_4b, x14_4b, x17_4b, f4b⟩ := cl2_run hA2 ok hj p4
      ((kp4 _ (by decide)).trans rg3b.x8) ((kp4 _ (by decide)).trans rg3b.x19)
      ((kp4 _ (by decide)).trans rg3b.x22) ((kp4 _ (by decide)).trans rg3b.x23)
    have kp4b : ∀ r, r ∉ [Reg.x1, .x6, .x13, .x14, .x17] → t4b.getReg r = t4.getReg r := f4b.1
    have n4b : NodeRegs t4b .x10 .x11 .x12 mid :=
      ⟨(kp4b _ (by decide)).trans n4.1, (kp4b _ (by decide)).trans n4.2.1, (kp4b _ (by decide)).trans n4.2.2⟩
    have c2 := chainCall hch p4b ra4b c.pos c.r c.ow c.d j (c.cap - c.e) c.e mid (by omega) n4b
      x13_4b x14_4b ((kp4b _ (by decide)).trans x15_4) ((kp4b _ (by decide)).trans x16_4) x17_4b
    refine (Run.steps ((s3b.trans s4).trans s4b) le_rfl (Run.bind c2 (K' := 1 + 7) (B' := 0) fun t5 fin ⟨p5, n5, f5⟩ => ?_)).mono
      (by omega) le_rfl fun _ _ h => h
    have kp5 : ∀ r, r ∉ callerClob → t5.getReg r = t4b.getReg r := f5.1
    have h24_5 : t5.getReg .x24 = -1#64 := (kp5 .x24 (by decide)).trans ((kp4b .x24 (by decide)).trans x24_4)
    have h24_ne : t5.getReg .x24 ≠ W j := by
      rw [h24_5]; intro heq; have ht := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by omega)] at ht; simp at ht; omega
    obtain ⟨t5b, s5b, p5b, f5b⟩ := cl2b_run hA2 p5 (by omega)
      ((kp5 .x19 (by decide)).trans ((kp4b .x19 (by decide)).trans ((kp4 .x19 (by decide)).trans rg3b.x19))) (Or.inr h24_ne)
    rw [if_neg h24_ne] at p5b
    have kp5b : ∀ r, t5b.getReg r = t5.getReg r := fun r => f5b.1 r (by simp)
    have f15b : Fr allClob c.wr u t5b :=
      (((((((f1.weaken hcl_all (by simp [Sub])).trans (f1b.weaken (by decide) (by simp [Sub]))).trans
        (f2.weaken (by decide) (by simp [Sub]))).trans (f3.weaken hcl_all hhb_sub)).trans
        (f3b.weaken (by decide) (by simp [Sub]))).trans (f4.weaken (by decide) hsl_sub)).trans
        (f4b.weaken (by decide) (by simp [Sub]))).trans
        ((f5.weaken hcl_all hhb_sub).trans (f5b.weaken (by decide) (by simp [Sub])))
    have arr5b : Arr t5b c.out j fun k => (as.getD k (0, 0)).1 :=
      ((((((((hI.arr.frame f1.2 (by omega) (by simp)).frame f1b.2 (by omega) (by simp)).frame
        f2.2 (by omega) (by simp)).frame f3.2 (by omega) (by simp [hbR]; omega)).frame
        f3b.2 (by omega) (by simp)).frame f4.2 (by omega) (by simp; omega)).frame
        f4b.2 (by omega) (by simp)).frame f5.2 (by omega) (by simp [hbR]; omega)).frame
        f5b.2 (by omega) (by simp)
    have ed5b : c.sib < j + 1 → Nd t5b c.slot ((as ++ [(fin, mid)]).getD c.sib (0, 0)).2 := fun _ => by
      rw [getD_push, hl, if_neg (by omega), if_pos hsib.symm]
      exact ((nd4.frame f4b.2 (by omega) (by simp)).frame f5.2 (by omega) (by simp [hbR]; omega)).frame f5b.2 (by omega) (by simp)
    have n5b : NodeRegs t5b .x10 .x11 .x12 fin := ⟨(kp5b _).trans n5.1, (kp5b _).trans n5.2.1, (kp5b _).trans n5.2.2⟩
    have hget : ∀ r, r ∉ callerClob → r ≠ .x24 → t5b.getReg r = t3b.getReg r := fun r h1 h2 =>
      (kp5b r).trans ((kp5 r h1).trans ((kp4b r fun h => h1 (by simp [callerClob]; simp at h; tauto)).trans
        (kp4 r fun h => by simp at h; rcases h with rfl | rfl | rfl; exact h1 (by decide); exact h1 (by decide); exact h2 rfl)))
    obtain ⟨t6, s6, inv6⟩ := hfinish p5b
      ((hget .x8 (by decide) (by decide)).trans rg3b.x8) ((hget .x9 (by decide) (by decide)).trans rg3b.x9)
      ((hget .x18 (by decide) (by decide)).trans rg3b.x18) ((hget .x19 (by decide) (by decide)).trans rg3b.x19)
      ((hget .x20 (by decide) (by decide)).trans rg3b.x20) ((hget .x21 (by decide) (by decide)).trans rg3b.x21)
      ((hget .x22 (by decide) (by decide)).trans rg3b.x22) ((hget .x23 (by decide) (by decide)).trans rg3b.x23)
      (by rw [kp5b, h24_5, if_neg (by omega)])
      ((hget .x25 (by decide) (by decide)).trans rg3b.x25) ((hget .x26 (by decide) (by decide)).trans rg3b.x26)
      ((hget .x27 (by decide) (by decide)).trans rg3b.x27) n5b f15b arr5b ed5b
    exact (Run.steps (s5b.trans s6) le_rfl (Run.ret inv6)).mono (by omega) le_rfl fun _ _ h => h
  · rw [if_neg hsib] at p1 ⊢
    obtain ⟨t2, s2, p2, ra2, x13_2, x14_2, x17_2, f2⟩ := cl2_run hA2 ok hj p1 rg1.x8 rg1.x19 rg1.x22 rg1.x23
    have rg2 := rg1.keep f2.1 (by decide)
    have n2 : NodeRegs t2 .x10 .x11 .x12 (c.g j) :=
      ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    have cf := chain_full ok.e (chainCall hch p2 ra2 c.pos c.r c.ow c.d j 0 c.cap (c.g j) (by omega) n2
      x13_2 x14_2 ((f2.1 _ (by decide)).trans x15_1) ((f2.1 _ (by decide)).trans x16_1) x17_2)
    refine (Run.steps (s1.trans s2) le_rfl (Run.andThen (c := 1 + 7) cf fun t3 b ⟨p3, n3, f3⟩ => ?_)).mono
      (by omega) le_rfl fun _ _ h => h
    have rg3 := rg2.keep f3.1 (by decide)
    have h24_ne : t3.getReg .x24 ≠ W j := by
      rw [rg3.x24]; split_ifs with hle
      · intro heq; have ht := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt ok.sib, bv_ofNat_toNat_of_lt (by omega)] at ht; exact hsib ht.symm
      · intro heq; have ht := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by omega)] at ht; simp at ht; omega
    obtain ⟨t3b, s3b, p3b, f3b⟩ := cl2b_run hA2 p3 (by omega) rg3.x19 (Or.inr h24_ne)
    rw [if_neg h24_ne] at p3b
    have rg3b := rg3.keep f3b.1 (by decide)
    have n3b : NodeRegs t3b .x10 .x11 .x12 b.1 :=
      ⟨(f3b.1 _ (by simp)).trans n3.1, (f3b.1 _ (by simp)).trans n3.2.1, (f3b.1 _ (by simp)).trans n3.2.2⟩
    have f13b : Fr allClob c.wr u t3b :=
      (((f1.weaken hcl_all (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans
        (f3.weaken hcl_all hhb_sub)).trans (f3b.weaken (by decide) (by simp [Sub]))
    have arr3b : Arr t3b c.out j fun k => (as.getD k (0, 0)).1 :=
      (((hI.arr.frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame
        f3.2 (by omega) (by simp [hbR]; omega)).frame f3b.2 (by omega) (by simp)
    have ed3b : c.sib < j + 1 → Nd t3b c.slot ((as ++ [b]).getD c.sib (0, 0)).2 := fun hs => by
      have hlt : c.sib < j := by omega
      rw [getD_push, hl, if_pos hlt]
      exact ((((hI.edge hlt).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame
        f3.2 (by omega) (by simp [hbR]; omega)).frame f3b.2 (by omega) (by simp)
    have h24_next : t3b.getReg .x24 = if j + 1 ≤ c.sib then W c.sib else -1#64 := by
      rw [rg3b.x24]; split_ifs <;> first | rfl | omega
    obtain ⟨t4, s4, inv4⟩ := hfinish p3b rg3b.x8 rg3b.x9 rg3b.x18 rg3b.x19 rg3b.x20 rg3b.x21 rg3b.x22 rg3b.x23
      h24_next rg3b.x25 rg3b.x26 rg3b.x27 n3b f13b arr3b ed3b
    exact ⟨t4, 1 + 7, le_rfl, s3b.trans s4, inv4⟩
theorem cl_loop (hA2 : CodeAt im 0x295c ownerHoleA2) (hch : CodeAt im 0x2ea4 CODE_run_chain) {c : CL} (ok : c.Ok) (hn : 0 < c.n) (hpc : s.pc = 0x295c#64)
    (rg : c.Regs s 0) (hin : InAt s c) :
    Run im s (seqM (fun j => ftsChainSaveM c.U c.pos c.r c.ow c.d j c.e (c.g j)) c.n 0)
      (c.n * (47 + 21 * c.cap) + 40) (c.n * c.cap) fun t as =>
        as.length = c.n ∧ t.pc = 0x29d0#64 ∧ c.Regs t c.n ∧ Fr allClob c.wr s t ∧
        Arr t c.out c.n (fun j => (as.getD j (0, 0)).1) ∧
        (c.sib < c.n → Nd t c.slot (as.getD c.sib (0, 0)).2) := by
  refine (Run.seq_one_heavy (k := c.sib) (D := 40) (Inv := c.Inv s) (fun j as u hj hl hI => cl_one hA2 hch ok hj hl hin hI)
    ⟨by rw [if_pos hn]; exact hpc, rg, fun _ _ => rfl, fun _ _ => rfl,
      fun _ h => absurd h (by omega), fun h => absurd h (by omega)⟩).mono le_rfl le_rfl ?_
  rintro t as ⟨hl, hI⟩
  exact ⟨hl, by rw [hI.pc, if_neg (by omega)], hI.regs, ⟨hI.keep, hI.mem⟩, hI.arr, hI.edge⟩
theorem bv_and_511 (n : Nat) : BitVec.ofNat 64 n &&& 511#64 = BitVec.ofNat 64 (n % 512) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod _ 9,
    Nat.mod_mod_of_dvd _ (show 2 ^ 9 ∣ 2 ^ 64 by decide)]
  exact (Nat.mod_eq_of_lt (by omega)).symm
theorem bv_and_7 (n : Nat) : BitVec.ofNat 64 n &&& 7#64 = BitVec.ofNat 64 (n % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.and_two_pow_sub_one_eq_mod _ 3,
    Nat.mod_mod_of_dvd _ (show 2 ^ 3 ∣ 2 ^ 64 by decide)]
  exact (Nat.mod_eq_of_lt (by omega)).symm
theorem mergeStore_run (hW : CodeAt im 0x33a4 ownerHoleW) (hmg : CodeAt im 0x2460 CODE_hash_merge_m)
    (hnd : CodeAt im 0x3924 CODE_hout_node_c1) {kind r w j d inp out : Nat} {a b : Node} {ret : Word}
    (hk : kind < 16) (hr : r < 16) (hj : j < 4096) (hd : d < 32)
    (hinp8 : inp % 8 = 0) (hinpB : inp + 56 ≤ 0x1000000)
    (hout8 : out % 8 = 0) (houtB : out + 24 ≤ 0x1000000)
    (ha : Nd s inp a) (hb : Nd s (inp + 32) b)
    (hpc : s.pc = 0x33a4#64) (h8 : s.getReg .x8 = W w) (h18 : s.getReg .x18 = W out)
    (h19 : s.getReg .x19 = W j) (h21 : s.getReg .x21 = W inp)
    (h22 : s.getReg .x22 = ret) (h23 : s.getReg .x23 = W (kind * 256 + r * 4096 + d * 2 ^ 28)) :
    Run im s (hQuery (wireCircuit 1 le_rfl kind r w j d 0 [a, b]) >>= fun ans => pure (chainNodeOf ans))
      53 1 fun t res =>
        t.pc = (ret &&& ~~~1#64) ∧
        t.getReg .x18 = W (out + 32) ∧ t.getReg .x19 = W (j + 1) ∧
        Nd t out res ∧
        Fr (callerClob ++ [.x18, .x19]) [hbR, (out, out + 24)] s t := by
  have hs1 : Steps im s 10 10 (bMS1.res.toState s) := blkW bMS1 hW (by decide) rfl hpc (by
    ev [bMS1.res, h21, bv_ofNat_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega))
  let t1 := bMS1.res.toState s
  have f1 : Fr callerClob [] s t1 := frR rfl rfl _
  have p1 : t1.pc = 0x2460#64 := rfl
  have ra1 : t1.getReg .x1 &&& ~~~1#64 = 0x33cc#64 := by ev [t1, bMS1.res]; decide
  have a0_1 : t1.getReg .x10 = packHdr0 0 kind r j d 0 0 := by
    ev [t1, bMS1.res, h19, h23]
    exact hdr_eq hk hr hj hd
  have a1_1 : t1.getReg .x11 = W w := by ev [t1, bMS1.res, h8]
  have na1 : NodeRegs t1 .x12 .x13 .x14 a := by
    refine ⟨?_, ?_, ?_⟩
    · ev [t1, bMS1.res, h21]; exact ha.1
    · ev [t1, bMS1.res, h21, bv_ofNat_add]; exact ha.2.1
    · ev [t1, bMS1.res, h21, bv_ofNat_add]; exact ha.2.2
  have nb1 : NodeRegs t1 .x15 .x16 .x17 b := by
    refine ⟨?_, ?_, ?_⟩
    · ev [t1, bMS1.res, h21, bv_ofNat_add]; exact hb.1
    · ev [t1, bMS1.res, h21, bv_ofNat_add]; rw [show inp + 40 = inp + 32 + 8 by omega]; exact hb.2.1
    · ev [t1, bMS1.res, h21, bv_ofNat_add]; rw [show inp + 48 = inp + 32 + 16 by omega]; exact hb.2.2
  have hcl_sub : ∀ r ∈ callerClob, r ∈ callerClob ++ [Reg.x18, .x19] := by decide
  have hm := mergeCall hmg p1 ra1 kind r w j d a b a0_1 a1_1 na1 nb1
  refine (Run.steps hs1 le_rfl (Run.bind hm (K' := 2 + 15 + 6) (B' := 0) fun t2 ans ⟨p2, hout2, f2⟩ => ?_)).mono
    (by omega) (by omega) fun _ _ h => h
  have hs2 : Steps im t2 2 2 (bMS2.res.toState t2) := blkW bMS2 hW (by decide) rfl p2 trivial
  let t3 := bMS2.res.toState t2
  have f3 : Fr callerClob [] t2 t3 := frR rfl rfl _
  have ra3 : t3.getReg .x1 &&& ~~~1#64 = 0x33d4#64 := by ev [t3, bMS2.res]; decide
  obtain ⟨t4, s4, p4, n4, f4⟩ := c1Call hnd (rfl : t3.pc = 0x3924#64) ra3 rfl fun i hi => (f3.2 _ (by simp)).trans (hout2 i hi)
  have h18_4 : t4.getReg .x18 = W out := by
    rw [f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h18
  have h19_4 : t4.getReg .x19 = W j := by
    rw [f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h19
  have h22_4 : t4.getReg .x22 = ret := by
    rw [f4.1 _ (by decide), f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h22
  have hs5 : Steps im t4 6 6 (bMS3.res.toState t4) := blkW bMS3 hW (by decide) rfl p4 (by
    ev [bMS3.res, h18_4, bv_ofNat_add]
    exact ⟨av8 (by omega) (by omega), av8 (by omega) (by omega), av8 (by omega) (by omega)⟩)
  let t5 := bMS3.res.toState t4
  obtain ⟨nd5, m5⟩ := store3 (s := t4) (t := t5) (a := out) (nd := chainNodeOf ans) (fun _ => rfl) (by omega)
    (by ev [h18_4, BitVec.add_zero]) (by ev [h18_4, bv_ofNat_add]) (by ev [h18_4, bv_ofNat_add])
    (by ev [n4.1]) (by ev [n4.2.1]) (by ev [n4.2.2])
  have f5 : Fr [.x18, .x19] [(out, out + 24)] t4 t5 := ⟨SymState.regsPreserved rfl t4 _, m5⟩
  have fAll : Fr (callerClob ++ [.x18, .x19]) [hbR, (out, out + 24)] s t5 :=
    (((f1.weaken hcl_sub (by simp [Sub])).trans (f2.weaken hcl_sub (by simp [Sub]))).trans
      ((f3.weaken hcl_sub (by simp [Sub])).trans (f4.weaken hcl_sub (by simp [Sub])))).trans
      (f5.weaken (by decide) (by simp [Sub]))
  refine (Run.steps hs2 le_rfl (Run.steps s4 (by decide) (Run.steps hs5 le_rfl (Run.ret ⟨?_, ?_, ?_, nd5, fAll⟩)))).mono
    (by omega) le_rfl fun _ _ h => h
  · ev [t5, bMS3.res, h22_4]; rfl
  · ev [t5, bMS3.res, h18_4, bv_ofNat_add]
  · ev [t5, bMS3.res, h19_4, bv_ofNat_add]
theorem ml_one (hW : CodeAt im 0x33a4 ownerHoleW) (hB2 : CodeAt im 0x4c90 ownerHoleB2) (hmg : CodeAt im 0x2460 CODE_hash_merge_m)
    (hnd : CodeAt im 0x3924 CODE_hout_node_c1) {U pos ow src x : Nat} {tops : List (Node × Node)}
    (hu : U = 16 ∨ U = 32 ∨ U = 64) (how : ow < U) (hx : x < 16)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000) (htlen : tops.length = nOwners U 1) (htops : TopsAt s src tops)
    (hpc : s.pc = 0x4c94#64) (h8 : s.getReg .x8 = W (bgsWord1 pos 0 ow)) (h9 : s.getReg .x9 = W src)
    (h18 : s.getReg .x18 = W (0x5c400 + 32 * x)) (h19 : s.getReg .x19 = W x)
    (h20 : s.getReg .x20 = W (16 * ow)) (h23 : s.getReg .x23 = W 0x400) :
    Run im s (hQuery (wireBgsMerge pos 0 ow x (tops.getD (child 0 ow x) 0).1 (tops.getD (child 0 ow x) 0).2) >>= fun ans => pure (chainNodeOf ans, (0 : Node)))
      60 1 fun t b =>
        t.pc = (if x + 1 < 16 then 0x4c94#64 else 0x4cb0#64) ∧
        t.getReg .x8 = W (bgsWord1 pos 0 ow) ∧ t.getReg .x9 = W src ∧ t.getReg .x18 = W (0x5c400 + 32 * (x + 1)) ∧
        t.getReg .x19 = W (x + 1) ∧ t.getReg .x20 = W (16 * ow) ∧ t.getReg .x23 = W 0x400 ∧
        Nd t (0x5c400 + 32 * x) b.1 ∧ Fr allClob [hbR, (0x5c400 + 32 * x, 0x5c400 + 32 * x + 24)] s t := by
  have hch : child 0 ow x < tops.length := by
    rw [htlen]; simp only [child, roundL, nOwners, show (0 : Nat) < 2 by decide, show (1 : Nat) ≠ 0 by decide, ite_true, ite_false]
    rcases hu with rfl | rfl | rfl <;> omega
  have hchB : child 0 ow x < 512 := by unfold child; omega
  have haddr : ((s.getReg .x20 + s.getReg .x19 &&& 511#64) <<< (6 : Nat)) + s.getReg .x9 =
      W (src + 64 * child 0 ow x) := by
    rw [h20, h19, h9, bv_ofNat_add, bv_and_511, shl_nat, bv_ofNat_add]
    congr 1; unfold child roundL; simp only [show (0 : Nat) < 2 by decide, if_true]; omega
  obtain ⟨ndL, ndR⟩ := htops (child 0 ow x) hch
  rw [nd_iff] at ndL ndR
  have hs1 : Steps im s 5 5 (bML1.res.toState s) := blkB2 bML1 hB2 (by decide) rfl hpc trivial
  let t1 := bML1.res.toState s
  have f1 : Fr [.x6, .x21, .x22] [] s t1 := frR rfl rfl _
  have hms := mergeStore_run hW hmg hnd (kind := KIND_BGS_LEAF) (r := 0) (w := bgsWord1 pos 0 ow) (j := x) (d := 0)
    (inp := src + 64 * child 0 ow x) (out := 0x5c400 + 32 * x)
    (a := (tops.getD (child 0 ow x) 0).1) (b := (tops.getD (child 0 ow x) 0).2) (ret := 0x4ca8#64)
    (by decide) (by decide) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega)
    (ndL.frame f1.2 (by omega) (by simp)) (ndR.frame f1.2 (by omega) (by simp))
    rfl ((f1.1 _ (by decide)).trans h8) ((f1.1 _ (by decide)).trans h18) ((f1.1 _ (by decide)).trans h19)
    (by ev [t1, bML1.res, show (6#64).toNat % 64 = 6 from rfl, haddr]) rfl ((f1.1 _ (by decide)).trans h23)
  have hms' : Run im t1 (hQuery (wireBgsMerge pos 0 ow x (tops.getD (child 0 ow x) 0).1 (tops.getD (child 0 ow x) 0).2) >>=
      fun ans => pure (chainNodeOf ans, (0 : Node))) 53 1 fun t b =>
        t.pc = (0x4ca8#64 &&& ~~~1#64) ∧ t.getReg .x18 = W (0x5c400 + 32 * x + 32) ∧ t.getReg .x19 = W (x + 1) ∧
        Nd t (0x5c400 + 32 * x) b.1 ∧ Fr (callerClob ++ [.x18, .x19]) [hbR, (0x5c400 + 32 * x, 0x5c400 + 32 * x + 24)] t1 t := by
    have := Run.bind hms (f := fun v => pure (v, (0 : Node))) (K' := 0) (B' := 0)
      (Q := fun t b => t.pc = (0x4ca8#64 &&& ~~~1#64) ∧ t.getReg .x18 = W (0x5c400 + 32 * x + 32) ∧ t.getReg .x19 = W (x + 1) ∧
        Nd t (0x5c400 + 32 * x) b.1 ∧ Fr (callerClob ++ [.x18, .x19]) [hbR, (0x5c400 + 32 * x, 0x5c400 + 32 * x + 24)] t1 t)
      (fun t v hv => Run.ret hv)
    simpa [bind_assoc, pure_bind, wireBgsMerge] using this
  refine (Run.steps hs1 le_rfl (Run.andThen (c := 2) hms' fun t2 b ⟨p2, r18_2, r19_2, nd2, f2⟩ => ?_)).mono
    (by omega) le_rfl fun _ _ h => h
  have p2' : t2.pc = 0x4ca8#64 := p2.trans (by decide)
  have hs2 : Steps im t2 2 2 (bML2.res.toState t2) := blkB2 bML2 hB2 (by decide) rfl p2' trivial
  let t3 := bML2.res.toState t2
  have f3 : Fr [.x6] [] t2 t3 := frR rfl rfl _
  have fAll : Fr allClob [hbR, (0x5c400 + 32 * x, 0x5c400 + 32 * x + 24)] s t3 :=
    ((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (Sub.refl _))).trans
      (f3.weaken (by decide) (by simp [Sub]))
  refine ⟨t3, 2, le_rfl, hs2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nd2.frame f3.2 (by omega) (by simp), fAll⟩
  · ev [t3, bML2.res, r19_2, ne_nat (show x + 1 < 2 ^ 64 by omega) (by decide : 16 < 2 ^ 64)]
    by_cases h : x + 1 = 16
    · simp [h]
    · have : x + 1 < 16 := by omega
      simp [h, this]
  · rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h8
  · rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h9
  · rw [f3.1 _ (by decide), r18_2]; congr 1
  · rw [f3.1 _ (by decide), r19_2]
  · rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h20
  · rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h23
theorem ml_loop (hW : CodeAt im 0x33a4 ownerHoleW) (hB2 : CodeAt im 0x4c90 ownerHoleB2) (hmg : CodeAt im 0x2460 CODE_hash_merge_m)
    (hnd : CodeAt im 0x3924 CODE_hout_node_c1) {U pos ow src : Nat} {tops : List (Node × Node)}
    (hu : U = 16 ∨ U = 32 ∨ U = 64) (how : ow < U)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000) (htlen : tops.length = nOwners U 1) (htops : TopsAt s src tops)
    (hpc : s.pc = 0x4c90#64) (h8 : s.getReg .x8 = W (bgsWord1 pos 0 ow)) (h9 : s.getReg .x9 = W src)
    (h18 : s.getReg .x18 = W 0x5c400) (h19 : s.getReg .x19 = W 0) (h20 : s.getReg .x20 = W (16 * ow)) :
    Run im s (seqM (fun x => hQuery (wireBgsMerge pos 0 ow x (tops.getD (child 0 ow x) 0).1 (tops.getD (child 0 ow x) 0).2) >>= fun ans => pure (chainNodeOf ans, (0 : Node))) 16 0)
      (1 + 16 * 60 + 2) 16 fun t lv =>
        lv.length = 16 ∧ t.pc = 0x3400#64 ∧ t.getReg .x5 = 0x4000#64 ∧ t.getReg .x8 = W (bgsWord1 pos 0 ow) ∧
        Arr t 0x5c400 16 (fun j => (lv.getD j (0, 0)).1) ∧ Fr allClob [hbR, (0x5c400, 0x5c600)] s t := by
  have hs0 : Steps im s 1 1 (bML0.res.toState s) := blkB2 bML0 hB2 (by decide) rfl hpc trivial
  let s0 := bML0.res.toState s
  have f0 : Fr [.x23] [] s s0 := frR rfl rfl _
  have htops0 : TopsAt s0 src tops := tops_frame f0.2 (by omega)
    (by rw [htlen]; unfold nOwners; rcases hu with rfl | rfl | rfl <;> decide) (by simp) htops
  let Inv : Nat → List (Node × Node) → MachineState → Prop := fun x as u =>
    u.pc = (if x < 16 then 0x4c94#64 else 0x4cb0#64) ∧ u.getReg .x8 = W (bgsWord1 pos 0 ow) ∧
    u.getReg .x9 = W src ∧ u.getReg .x18 = W (0x5c400 + 32 * x) ∧ u.getReg .x19 = W x ∧
    u.getReg .x20 = W (16 * ow) ∧ u.getReg .x23 = W 0x400 ∧
    Arr u 0x5c400 x (fun j => (as.getD j (0, 0)).1) ∧
    Fr allClob [hbR, (0x5c400, 0x5c600)] s0 u
  have hloop := Run.seq (f := fun x => hQuery (wireBgsMerge pos 0 ow x (tops.getD (child 0 ow x) 0).1 (tops.getD (child 0 ow x) 0).2) >>= fun ans => pure (chainNodeOf ans, (0 : Node)))
    (n := 16) (Inv := Inv) (K := 60) (B := 1) (fun x as u hx hl hI => by
    obtain ⟨pu, r8, r9, r18, r19, r20, r23, arr, fu⟩ := hI
    rw [if_pos hx] at pu
    have ht' : TopsAt u src tops := tops_frame fu.2 (by omega)
      (by rw [htlen]; unfold nOwners; rcases hu with rfl | rfl | rfl <;> decide)
      (by intro n h1 h2 r hr; simp [hbR] at hr; rcases hr with rfl | rfl <;> omega) htops0
    refine (ml_one hW hB2 hmg hnd hu how hx hsrc htlen ht' pu r8 r9 r18 r19 r20 r23).mono le_rfl le_rfl ?_
    rintro t b ⟨pt, t8, t9, t18, t19, t20, t23, nd, ft⟩
    have hsub : Sub [hbR, (0x5c400 + 32 * x, 0x5c400 + 32 * x + 24)] [hbR, (0x5c400, 0x5c600)] := by
      intro r hr; simp at hr; rcases hr with rfl | rfl
      · exact ⟨hbR, by simp, le_rfl, le_rfl⟩
      · exact ⟨(0x5c400, 0x5c600), by simp, by omega, by omega⟩
    have hpush := arr.push (by omega) nd ft.2 (by intro r hr; simp [hbR] at hr; rcases hr with rfl | rfl <;> omega)
    refine ⟨pt, t8, t9, t18, t19, t20, t23, fun j hj => ?_, fu.trans (ft.weaken (fun _ h => h) hsub)⟩
    dsimp only; have := hpush j hj; dsimp only at this; rw [getD_push, hl]
    by_cases hlt : j < x
    · rw [if_pos hlt] at this ⊢; exact this
    · obtain rfl : j = x := by omega
      rw [if_neg hlt, if_pos rfl] at this ⊢; exact this)
    ⟨rfl, (f0.1 _ (by decide)).trans h8, (f0.1 _ (by decide)).trans h9, (f0.1 _ (by decide)).trans h18,
      (f0.1 _ (by decide)).trans h19, (f0.1 _ (by decide)).trans h20, rfl, fun _ h => absurd h (by omega), Fr.refl _ _ _⟩
  refine (Run.steps hs0 le_rfl (Run.andThen (c := 2) hloop fun t lv ⟨hl, pt, r8, _, _, _, _, _, arr, ft⟩ => ?_)).mono
    (by omega) (by omega) fun _ _ h => h
  rw [if_neg (by decide)] at pt
  have hsEnd : Steps im t 2 2 (bMLend.res.toState t) := blkB2 bMLend hB2 (by decide) rfl pt trivial
  let t1 := bMLend.res.toState t
  have fEnd : Fr [.x5] [] t t1 := frR rfl rfl _
  have fAll : Fr allClob [hbR, (0x5c400, 0x5c600)] s t1 :=
    ((f0.weaken (by decide) (by simp [Sub])).trans ft).trans (fEnd.weaken (by decide) (by simp [Sub]))
  exact ⟨t1, 2, le_rfl, hsEnd, hl, rfl, rfl, (fEnd.1 _ (by decide)).trans r8, arr.frame fEnd.2 (by decide) (by simp), fAll⟩
theorem nl_one (hW : CodeAt im 0x33a4 ownerHoleW) (hmg : CodeAt im 0x2460 CODE_hash_merge_m)
    (hnd : CodeAt im 0x3924 CODE_hout_node_c1) {pos r ow d p : Nat} {ends : List Node}
    (hr : 1 ≤ r) (hr15 : r < 15) (hd4 : d < 4) (hp : p < 2 ^ d)
    (harr : Arr s 0x5c200 (2 ^ (d + 1)) fun j => ends.getD j 0)
    (hpc : s.pc = 0x33f0#64) (h8 : s.getReg .x8 = W (bgsWord1 pos 0 ow))
    (h18 : s.getReg .x18 = W (0x5c400 + 32 * p)) (h19 : s.getReg .x19 = W p)
    (h20 : s.getReg .x20 = W (2 ^ d)) (h21 : s.getReg .x21 = W (0x5c200 + 64 * p))
    (h23 : s.getReg .x23 = W (0x500 + r * 4096 + d * 2 ^ 28)) :
    Run im s (ftsNodeM pos r ow d p 0 (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0))
      56 1 fun t b =>
        t.pc = (if p + 1 < 2 ^ d then 0x33f0#64 else 0x33fc#64) ∧
        t.getReg .x8 = W (bgsWord1 pos 0 ow) ∧ t.getReg .x18 = W (0x5c400 + 32 * (p + 1)) ∧
        t.getReg .x19 = W (p + 1) ∧ t.getReg .x20 = W (2 ^ d) ∧
        t.getReg .x21 = W (0x5c200 + 64 * (p + 1)) ∧
        t.getReg .x23 = W (0x500 + r * 4096 + d * 2 ^ 28) ∧
        Nd t (0x5c400 + 32 * p) b ∧ Fr allClob [hbR, (0x5c400 + 32 * p, 0x5c400 + 32 * p + 24)] s t := by
  have h2d : 2 ^ d ≤ 8 := by interval_cases d <;> decide
  have hL : Nd s (0x5c200 + 64 * p) (ends.getD (2 * p) 0) := by
    have := harr (2 * p) (by rw [pow_succ]; omega)
    rwa [show 0x5c200 + 32 * (2 * p) = 0x5c200 + 64 * p by omega] at this
  have hR : Nd s (0x5c200 + 64 * p + 32) (ends.getD (2 * p + 1) 0) := by
    have := harr (2 * p + 1) (by rw [pow_succ]; omega)
    rwa [show 0x5c200 + 32 * (2 * p + 1) = 0x5c200 + 64 * p + 32 by omega] at this
  have hs1 : Steps im s 1 1 (bNL1.res.toState s) := blkW bNL1 hW (by decide) rfl hpc trivial
  let t1 := bNL1.res.toState s
  have f1 : Fr [.x22] [] s t1 := frR rfl rfl _
  have hms := mergeStore_run hW hmg hnd (kind := KIND_BGS_NODE) (r := r) (w := bgsWord1 pos 0 ow) (j := p) (d := d)
    (inp := 0x5c200 + 64 * p) (out := 0x5c400 + 32 * p)
    (a := ends.getD (2 * p) 0) (b := ends.getD (2 * p + 1) 0) (ret := 0x33f4#64)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hL.frame f1.2 (by omega) (by simp)) (hR.frame f1.2 (by omega) (by simp))
    rfl ((f1.1 _ (by decide)).trans h8) ((f1.1 _ (by decide)).trans h18) ((f1.1 _ (by decide)).trans h19)
    ((f1.1 _ (by decide)).trans h21) rfl ((f1.1 _ (by decide)).trans h23)
  unfold ftsNodeM
  rw [if_neg (by omega)]
  change Run im s (hQuery (wireCircuit 1 le_rfl KIND_BGS_NODE r (bgsWord1 pos 0 ow) p d 0
    [ends.getD (2 * p) 0, ends.getD (2 * p + 1) 0]) >>= fun ans => pure (chainNodeOf ans)) 56 1 _
  refine (Run.steps hs1 le_rfl (Run.andThen (c := 2) hms fun t2 b ⟨p2, r18_2, r19_2, nd2, f2⟩ => ?_)).mono
    (by omega) le_rfl fun _ _ h => h
  have p2' : t2.pc = 0x33f4#64 := p2.trans (by decide)
  have hs2 : Steps im t2 2 2 (bNL2.res.toState t2) := blkW bNL2 hW (by decide) rfl p2' trivial
  let t3 := bNL2.res.toState t2
  have f3 : Fr [.x21] [] t2 t3 := frR rfl rfl _
  have r20_2 : t2.getReg .x20 = W (2 ^ d) := (f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans h20)
  have r21_2 : t2.getReg .x21 = W (0x5c200 + 64 * p) := (f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans h21)
  have fAll : Fr allClob [hbR, (0x5c400 + 32 * p, 0x5c400 + 32 * p + 24)] s t3 :=
    ((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (Sub.refl _))).trans
      (f3.weaken (by decide) (by simp [Sub]))
  refine ⟨t3, 2, le_rfl, hs2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nd2.frame f3.2 (by omega) (by simp), fAll⟩
  · ev [t3, bNL2.res, r19_2, r20_2, ne_nat (show p + 1 < 2 ^ 64 by omega) (show 2 ^ d < 2 ^ 64 by omega)]
    by_cases h : p + 1 = 2 ^ d
    · simp [h]
    · have : p + 1 < 2 ^ d := by omega
      simp [h, this]
  · rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h8
  · rw [f3.1 _ (by decide), r18_2]; congr 1
  · rw [f3.1 _ (by decide), r19_2]
  · rw [f3.1 _ (by decide), r20_2]
  · ev [t3, bNL2.res, r21_2, bv_ofNat_add]; congr 1
  · rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h23
theorem nl_loop (hW : CodeAt im 0x33a4 ownerHoleW) (hmg : CodeAt im 0x2460 CODE_hash_merge_m)
    (hnd : CodeAt im 0x3924 CODE_hout_node_c1) (hnl4 : CodeAt im 0x2d68 ownerNl4) {pos r ow d : Nat} {ends : List Node}
    (hr : 1 ≤ r) (hr15 : r < 15) (hd : 1 ≤ d) (hd4 : d < 4)
    (harr : Arr s 0x5c200 (2 ^ (d + 1)) fun j => ends.getD j 0)
    (hpc : s.pc = 0x33f0#64) (h8 : s.getReg .x8 = W (bgsWord1 pos 0 ow))
    (h18 : s.getReg .x18 = W 0x5c400) (h19 : s.getReg .x19 = W 0)
    (h20 : s.getReg .x20 = W (2 ^ d)) (h21 : s.getReg .x21 = W 0x5c200)
    (h23 : s.getReg .x23 = W (0x500 + r * 4096 + d * 2 ^ 28))
    (hmd : s.getMem 0x4530#64 = W d) :
    Run im s (seqM (fun p => ftsNodeM pos r ow d p 0 (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0)) (2 ^ d) 0)
      (2 ^ d * 56 + 6) (2 ^ d) fun t nxt =>
        nxt.length = 2 ^ d ∧ t.pc = 0x3400#64 ∧ t.getReg .x5 = 0x4000#64 ∧ t.getReg .x8 = W (bgsWord1 pos 0 ow) ∧
        t.getMem 0x4530#64 = W (d - 1) ∧ Arr t 0x5c400 (2 ^ d) (fun p => nxt.getD p 0) ∧
        Fr allClob [hbR, (0x4530, 0x4538), (0x5c400, 0x5c600)] s t := by
  have h2d : 2 ^ d ≤ 8 := by interval_cases d <;> decide
  have h2d0 : 0 < 2 ^ d := Nat.two_pow_pos d
  let Inv : Nat → List Node → MachineState → Prop := fun p as u =>
    u.pc = (if p < 2 ^ d then 0x33f0#64 else 0x33fc#64) ∧ u.getReg .x8 = W (bgsWord1 pos 0 ow) ∧
    u.getReg .x18 = W (0x5c400 + 32 * p) ∧ u.getReg .x19 = W p ∧ u.getReg .x20 = W (2 ^ d) ∧
    u.getReg .x21 = W (0x5c200 + 64 * p) ∧ u.getReg .x23 = W (0x500 + r * 4096 + d * 2 ^ 28) ∧
    Arr u 0x5c400 p (fun k => as.getD k 0) ∧ Fr allClob [hbR, (0x5c400, 0x5c600)] s u
  have hloop := Run.seq (f := fun p => ftsNodeM pos r ow d p 0 (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0))
    (n := 2 ^ d) (Inv := Inv) (K := 56) (B := 1) (fun p as u hp hl hI => by
    obtain ⟨pu, r8, r18, r19, r20, r21, r23, arr, fu⟩ := hI
    rw [if_pos hp] at pu
    have harr' : Arr u 0x5c200 (2 ^ (d + 1)) fun j => ends.getD j 0 :=
      harr.frame fu.2 (by rw [pow_succ]; omega) (by intro x hx; simp [hbR] at hx; rcases hx with rfl | rfl <;> (rw [pow_succ]; omega))
    refine (nl_one hW hmg hnd hr hr15 hd4 hp harr' pu r8 r18 r19 r20 r21 r23).mono le_rfl le_rfl ?_
    rintro t b ⟨pt, t8, t18, t19, t20, t21, t23, nd, ft⟩
    have hsub : Sub [hbR, (0x5c400 + 32 * p, 0x5c400 + 32 * p + 24)] [hbR, (0x5c400, 0x5c600)] := by
      intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact ⟨hbR, by simp, le_rfl, le_rfl⟩
      · exact ⟨(0x5c400, 0x5c600), by simp, by omega, by omega⟩
    have hpush := arr.push (by omega) nd ft.2 (by intro x hx; simp [hbR] at hx; rcases hx with rfl | rfl <;> omega)
    refine ⟨pt, t8, t18, t19, t20, t21, t23, fun k hk => ?_, fu.trans (ft.weaken (fun _ h => h) hsub)⟩
    dsimp only; have := hpush k hk; dsimp only at this; rw [getD_push, hl]
    by_cases hlt : k < p
    · rw [if_pos hlt] at this ⊢; exact this
    · obtain rfl : k = p := by omega
      rw [if_neg hlt, if_pos rfl] at this ⊢; exact this)
    ⟨by rw [if_pos h2d0]; exact hpc, h8, h18, h19, h20, h21, h23, fun _ h => absurd h (by omega), Fr.refl _ _ _⟩
  refine (Run.andThen (c := 6) hloop fun t nxt ⟨hl, pt, r8, _, _, _, _, _, arr, ft⟩ => ?_).mono
    le_rfl (by omega) fun _ _ h => h
  rw [if_neg (by omega)] at pt
  have hmd_t : t.getMem 0x4530#64 = W d := (ft.2 0x4530#64 (by simp [hbR])).trans hmd
  have hs4a : Steps im t 1 1 (bNL4J.res.toState t) := blkW bNL4J hW (by decide) rfl pt trivial
  let t1 := bNL4J.res.toState t
  have hs4b : Steps im t1 5 5 (bNL4M.res.toState t1) := symRun_sound bNL4M hnl4 t1 rfl trivial
  let t2 := bNL4M.res.toState t1
  have hm4 : MemEqOutside [(0x4530, 0x4538)] t t2 := by
    intro x hx
    have hne : x ≠ 0x4530#64 := by
      have := hx _ (List.mem_singleton.mpr rfl); rintro rfl; simp at this
    change (if x = 0x4530#64 then _ else t1.getMem x) = _
    rw [if_neg hne]; rfl
  have f4a : Fr allClob [hbR, (0x4530, 0x4538), (0x5c400, 0x5c600)] s t :=
    ft.weaken (fun _ h => h) (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp)
  have f4b : Fr [.x5, .x6] [(0x4530, 0x4538)] t t2 :=
    ⟨(SymState.regsPreserved (clob := []) rfl t _).trans (SymState.regsPreserved rfl t1 _) (by simp) (fun _ h => h), hm4⟩
  have f4 : Fr allClob [hbR, (0x4530, 0x4538), (0x5c400, 0x5c600)] s t2 :=
    f4a.trans (f4b.weaken (by decide) (by intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨(0x4530, 0x4538), by simp, le_rfl, le_rfl⟩))
  refine ⟨t2, 6, le_rfl, hs4a.trans hs4b, hl, rfl, rfl, (f4b.1 .x8 (by decide)).trans r8, ?_,
    arr.frame hm4 (by omega) (by simp), f4⟩
  change t1.getMem 0x4530#64 + 18446744073709551615#64 = W (d - 1)
  have ht1m : t1.getMem 0x4530#64 = W d := hmd_t
  rw [ht1m]
  have hd1 : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd1 with rfl | rfl | rfl <;> decide
theorem roundCap_ok (U ow r : Nat) (hr : r < 15) :
    Survive.roundCap U ow r % 8 = 0 ∧ Survive.roundCap U ow r + 8 ≤ 0x1000000 := by
  by_cases h1 : r = 1
  · subst h1
    simp only [Survive.roundCap, Survive.rankCap, Survive.rankBase, show (1 : Nat) ≠ 0 by decide, ite_false, ite_true]
    split_ifs <;> decide
  · simp only [Survive.roundCap, if_neg h1, Survive.RO_F_ROUNDS, Survive.RODATA_LO]; omega
theorem shr_and_255_eq_extractByte (w : Word) {d : Nat} (_hd : d < 8) :
    (w >>> (8 * d)) &&& 255#64 = (extractByte w d).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, extractByte_getLsbD]
  by_cases h8 : i < 8
  · have h255 : (255#64).getLsbD i = true := by interval_cases i <;> decide
    simp [h8, h255, hi, Nat.mul_comm 8 d]
  · have h255 : (255#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat]
      have hlt : 255 < 2 ^ i := lt_of_lt_of_le (by decide : 255 < 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_eq_false_of_lt hlt]
    simp [h8, h255]
theorem roundCap_extractByte {s : MachineState} (hro : BookMem s) {U ow r j : Nat} (hr : r < 15) (hj : j < 8) :
    (extractByte (s.getMem (W (Survive.roundCap U ow r))) j).zeroExtend 64 = W (Survive.roundField U ow r j) := by
  obtain ⟨h8, hB⟩ := roundCap_ok U ow r hr
  have hb := getByte_aligned_eq s (W (Survive.roundCap U ow r))
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8) 0 j hj
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero,
    bv_ofNat_toNat_of_lt (by omega : Survive.roundCap U ow r < 2 ^ 64)] at hb
  rw [← hb]
  exact hro.edge.roundCapByte U ow r j hr hj
theorem cap_word_extract {s : MachineState} (hro : BookMem s) {U ow r d : Nat} (hr : r < 15) (hd : d < 4) :
    (s.getMem (W (Survive.roundCap U ow r)) >>> ((W d <<< (3 : Nat)).toNat % 64)) &&& 255#64 =
      W (CodeW.capAt U ow r d) := by
  have hsh : (W d <<< (3 : Nat)).toNat % 64 = 8 * d := by
    rw [shl_nat, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [hsh, shr_and_255_eq_extractByte _ (by omega)]
  simpa [Survive.roundField, hd] using roundCap_extractByte hro hr (show d < 8 by omega)
theorem edge_byte_extract {s : MachineState} (hro : BookMem s) {U ow r : Nat} (hr : r < 15) :
    (extractByte (s.getMem (W (Survive.roundCap U ow r))) 7).zeroExtend 64 = W (1 + ftsEdgeOff r) := by
  simpa [Survive.roundField] using roundCap_extractByte hro hr (by decide : 7 < 8)
theorem capAt_le_17 (U ow r d : Nat) : CodeW.capAt U ow r d ≤ 17 := by
  unfold CodeW.capAt CodeW.capsAt CodeW.caps
  split_ifs <;> (rcases d with _ | _ | _ | _ | d <;> simp)
theorem owner_caps (gd : Item) (r ow : Nat) (hr : r < 15) :
    (ownerDigits gd r ow).length = (CodeW.capsAt gd.pos.U ow r).length ∧
    (ownerDigits gd r ow).sum = PairedVerify.weight gd.c r ∧
    ∀ d < (ownerDigits gd r ow).length,
      (ownerDigits gd r ow).getD d 0 ≤ CodeW.capAt gd.pos.U ow r d :=
  PairedVerify.atOwner_spec _ _ _ hr
theorem dig_le_cap (gd : Item) {r ow d : Nat} (hr : r < 15) (hd : d < (CodeW.capsAt gd.pos.U ow r).length) :
    (ownerDigits gd r ow).getD d 0 ≤ CodeW.capAt gd.pos.U ow r d := by
  obtain ⟨hl, _, hle⟩ := owner_caps gd r ow hr
  exact hle d (by omega)
theorem capsAt_len_ge_roundL (U ow r : Nat) (hr : r < 15) :
    roundL r ≤ (CodeW.capsAt U ow r).length := by
  by_cases h0 : r = 0
  · subst h0; simp [roundL, CodeW.capsAt, CodeW.caps]
  · by_cases h1 : r = 1
    · subst h1
      simp only [roundL, CodeW.capsAt, CodeW.caps, show (1 : Nat) < 2 by decide, show (1 : Nat) ≠ 0 by decide, ite_true, ite_false]
      split_ifs <;> decide
    · by_cases h14 : r < 14
      · simp [roundL, CodeW.capsAt, CodeW.caps, h0, h1, h14, show ¬ r < 2 by omega]
      · simp [roundL, CodeW.capsAt, CodeW.caps, h0, h1, h14, show ¬ r < 2 by omega]
def sibOf (act : Bool) (r d lf : Nat) : Nat :=
  if act then (lf / 2 ^ (roundL r - 1 - d)) ^^^ 1 else (2 ^ 64 - 1) / 2 ^ (roundL r - 1 - d) ^^^ 1
theorem sibOf_lt_pow64 (act : Bool) (r d lf : Nat) (hlf : lf < 2 ^ 64) : sibOf act r d lf < 2 ^ 64 := by
  unfold sibOf
  split_ifs
  · exact Nat.xor_lt_two_pow (lt_of_le_of_lt (Nat.div_le_self _ _) hlf) (by decide)
  · exact Nat.xor_lt_two_pow (lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)) (by decide)
theorem sibOf_true_lt {r d lf : Nat} (hd : d < roundL r) (hlf : lf < 2 ^ roundL r) :
    sibOf true r d lf < 2 ^ (d + 1) := by
  simp only [sibOf, ite_true]
  have hq : lf / 2 ^ (roundL r - 1 - d) < 2 ^ (d + 1) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show d + 1 + (roundL r - 1 - d) = roundL r by omega]
    exact hlf
  have h1 : 1 < 2 ^ (d + 1) := by rw [pow_succ]; have := Nat.two_pow_pos d; omega
  exact Nat.xor_lt_two_pow hq h1
theorem sibOf_false_ge {r d lf : Nat} (hd : d < roundL r) : 16 ≤ sibOf false r d lf := by
  have hrl : roundL r ≤ 4 := by unfold roundL; split_ifs <;> omega
  have hsh : roundL r - 1 - d ≤ 3 := by omega
  simp only [sibOf, Bool.false_eq_true, ite_false]
  generalize roundL r - 1 - d = k at hsh ⊢
  interval_cases k <;> decide
theorem bv_xor_one {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a ^^^ 1#64 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt (by decide : 1 < 2 ^ 64),
    bv_ofNat_toNat_of_lt (Nat.xor_lt_two_pow ha (by decide))]
theorem ownerBase_bounds {gd : Item} {r ow src dst : Nat} (hr : r < 15) (how : ow < nOwners gd.pos.U r)
    (hbuf : buffers r src dst) :
    ownerBase dst r ow % 8 = 0 ∧ 0xa0000 ≤ ownerBase dst r ow ∧
    ownerBase dst r ow + 64 * ownerPairs r = ownerBase dst r (ow + 1) ∧
    ownerBase dst r (ow + 1) ≤ dst + 0x8000 ∧ dst + 0x8000 ≤ 0xc8000 := by
  have hrm := owner_room_at (gd := gd) (r := r) (dst := dst) (i := ow + 1) (by omega)
  have hd : dst = 0xa0000 ∨ dst = 0xa8000 ∨ dst = 0xc0000 := by
    unfold buffers at hbuf; split_ifs at hbuf <;> omega
  refine ⟨?_, ?_, ?_, hrm, by omega⟩
  · unfold ownerBase ownerPairs; split_ifs <;> omega
  · unfold ownerBase; omega
  · unfold ownerBase; rw [Nat.mul_succ, Nat.add_assoc]
theorem ownerDigits_len_le4 (gd : Item) (r ow : Nat) : (ownerDigits gd r ow).length ≤ 4 := by
  by_cases hr : r < 15
  · rw [(owner_caps gd r ow hr).1]; unfold CodeW.capsAt CodeW.caps; split_ifs <;> decide
  · have eq : ownerDigits gd r ow = ownerDigits gd 14 ow := by
      change ownerDigits gd r ow = (CodeW.words 14).getD gd.c.last.2.val []
      simp only [ownerDigits,PairedVerify.atOwner,PairedVerify.edgeRank,CodeW.wordsAt,
        if_neg (by omega : ¬ (2 ≤ r ∧ r < 14)), if_neg (by omega : r ≠ 0),
        if_neg (by omega : r ≠ 1)]
      have hw : CodeW.words r = CodeW.words 14 := by
        unfold CodeW.words CodeW.caps CodeW.roundWt CodeW.roundE
        simp only [if_neg (by omega : r ≠ 0), if_neg (by omega : r ≠ 1),
          if_neg (by omega : ¬r < 2), if_neg (by omega : ¬r < 14)]
        rfl
      rw [hw]
    rw [eq,(owner_caps gd 14 ow (by decide)).1]
    exact (by decide : [9,12,17].length ≤ 4)
theorem leaf_lt_pow (gd : Item) {r : Nat} (hr : r < 15) : gd.ch.leaf r < 2 ^ roundL r := by
  unfold CodeW.Choice.leaf; rw [dif_pos hr]; exact (gd.ch.lf ⟨r, hr⟩).isLt
structure Env (s : MachineState) (gd : Item) (r ow dst d : Nat) : Prop where
  ro : BookMem s
  digs : OwnerDigs s gd r ow
  m_r : s.getMem 0x4500#64 = W r
  m_cap : s.getMem 0x4508#64 = W (Survive.roundCap gd.pos.U ow r)
  m_lf : s.getMem 0x4510#64 = (if decide (ow = gd.owner r) then W (gd.ch.leaf r) else -1)
  m_dst : s.getMem 0x4518#64 = W (ownerBase dst r ow)
  m_d : s.getMem 0x4530#64 = W d
  m_dmax : s.getMem 0x4538#64 = W (roundL r - 1)
theorem Env.frame {s t : MachineState} {gd : Item} {r ow dst d : Nat} {rs : List (Nat × Nat)}
    (h : Env s gd r ow dst d) (hm : MemEqOutside rs s t)
    (hro : ∀ n, bookBase ≤ n → ∀ x ∈ rs, n < x.1 ∨ x.2 ≤ n)
    (hdig : ∀ n, 0x1240 ≤ n → n < 0x1260 → ∀ x ∈ rs, n < x.1 ∨ x.2 ≤ n)
    (hscr : ∀ n, 0x4500 ≤ n → n < 0x4540 → ∀ x ∈ rs, n < x.1 ∨ x.2 ≤ n) :
    Env t gd r ow dst d := by
  refine ⟨ro_frame hm hro h.ro, fun j hj => ?_,
    (mem_nat hm (by decide) (hscr 0x4500 (by decide) (by decide))).trans h.m_r,
    (mem_nat hm (by decide) (hscr 0x4508 (by decide) (by decide))).trans h.m_cap,
    (mem_nat hm (by decide) (hscr 0x4510 (by decide) (by decide))).trans h.m_lf,
    (mem_nat hm (by decide) (hscr 0x4518 (by decide) (by decide))).trans h.m_dst,
    (mem_nat hm (by decide) (hscr 0x4530 (by decide) (by decide))).trans h.m_d,
    (mem_nat hm (by decide) (hscr 0x4538 (by decide) (by decide))).trans h.m_dmax⟩
  have hlen := ownerDigits_len_le4 gd r ow
  rw [← h.digs j hj, show ADDR_BGS_DIGS = W 0x1240 from rfl, bv_ofNat_add]
  exact mem_nat hm (by omega) (hdig (0x1240 + 8 * j) (by omega) (by omega))
theorem Env.stepD {s t : MachineState} {gd : Item} {r ow dst d d' : Nat} {rs : List (Nat × Nat)}
    (h : Env s gd r ow dst d) (hm : MemEqOutside rs s t) (hmd : t.getMem 0x4530#64 = W d')
    (hro : ∀ n, bookBase ≤ n → ∀ x ∈ rs, n < x.1 ∨ x.2 ≤ n)
    (hdig : ∀ n, 0x1240 ≤ n → n < 0x1260 → ∀ x ∈ rs, n < x.1 ∨ x.2 ≤ n)
    (hscr : ∀ n, (0x4500 ≤ n ∧ n < 0x4520 ∨ 0x4538 ≤ n ∧ n < 0x4540) → ∀ x ∈ rs, n < x.1 ∨ x.2 ≤ n) :
    Env t gd r ow dst d' := by
  refine ⟨ro_frame hm hro h.ro, fun j hj => ?_,
    (mem_nat hm (by decide) (hscr 0x4500 (by decide))).trans h.m_r,
    (mem_nat hm (by decide) (hscr 0x4508 (by decide))).trans h.m_cap,
    (mem_nat hm (by decide) (hscr 0x4510 (by decide))).trans h.m_lf,
    (mem_nat hm (by decide) (hscr 0x4518 (by decide))).trans h.m_dst,
    hmd,
    (mem_nat hm (by decide) (hscr 0x4538 (by decide))).trans h.m_dmax⟩
  have hlen := ownerDigits_len_le4 gd r ow
  rw [← h.digs j hj, show ADDR_BGS_DIGS = W 0x1240 from rfl, bv_ofNat_add]
  exact mem_nat hm (by omega) (hdig (0x1240 + 8 * j) (by omega) (by omega))
def levelOut (r d dst ow : Nat) : Nat :=
  if d = 0 ∨ r = 0 then ownerBase dst r ow else 0x5c200
def levelCL (gd : Item) (r ow dst d inp st : Nat) (g : Nat → Node) : CL where
  U := gd.pos.U
  pos := gd.pos.nat
  r := r
  ow := ow
  d := d
  ds := ownerDigits gd r ow
  inp := inp
  st := st
  n := 2 ^ (d + 1)
  out := levelOut r d dst ow
  sib := sibOf (decide (ow = gd.owner r)) r d (gd.ch.leaf r)
  slot := slotA (1 + ftsEdgeOff r + d)
  g := g
theorem level_run (hC : CodeAt im 0x3a6c ownerHoleC) (hA1 : CodeAt im 0x27b8 ownerHoleA1) {gd : Item} {r ow src dst d inp st : Nat} {g : Nat → Node}
    (hr : r < 15) (how : ow < nOwners gd.pos.U r) (hbuf : buffers r src dst)
    (hd : d < roundL r) (hd0 : r = 0 → d = 3)
    (hpc : s.pc = 0x3a6c#64) (h5 : s.getReg .x5 = 0x4000#64) (henv : Env s gd r ow dst d)
    (h8 : s.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow)) (h9 : s.getReg .x9 = W inp) (h21 : s.getReg .x21 = W st)
    (hin8 : inp % 8 = 0) (hst8 : st % 8 = 0) (hinlo : 0x5c400 ≤ inp) (hinhi : inp + st * 2 ^ (d + 1) + 24 ≤ 0x100000)
    (hio : d = 0 ∨ r = 0 → inp + st * 2 ^ (d + 1) + 24 ≤ ownerBase dst r ow ∨ ownerBase dst r (ow + 1) ≤ inp) :
    ∃ t k, k ≤ 35 ∧ Steps im s k k t ∧ t.pc = 0x295c#64 ∧
      (levelCL gd r ow dst d inp st g).Ok ∧ (levelCL gd r ow dst d inp st g).Regs t 0 ∧
      Fr allClob [] s t := by
  have hrl : roundL r ≤ 4 := by unfold roundL; split_ifs <;> omega
  have hpow_rl : 2 ^ roundL r ≤ 16 := by unfold roundL; split_ifs <;> decide
  have hd4 : d < 4 := by omega
  have h2d : 2 ^ (d + 1) ≤ 16 := by interval_cases d <;> decide
  have hfl : flagOf r d = 0 := by
    unfold flagOf; split_ifs with h
    · exfalso; rcases h with ⟨rfl, rfl⟩; simp [roundL] at hd
    · rfl
  obtain ⟨hcap8, hcapB⟩ := roundCap_ok gd.pos.U ow r hr
  obtain ⟨hob8, hobLo, hobStep, hobHi, hdstHi⟩ := ownerBase_bounds hr how hbuf
  have hoff := off_le r hr
  have hlf_lt : gd.ch.leaf r < 2 ^ roundL r := leaf_lt_pow gd hr
  have hdig_lt : d < (ownerDigits gd r ow).length := by
    rw [(owner_caps gd r ow hr).1]; exact lt_of_lt_of_le hd (capsAt_len_ge_roundL gd.pos.U ow r hr)
  have hsh8 : (W d <<< (3 : Nat)) = W (8 * d) := by rw [shl_nat]; congr 1; omega
  have hdig_addr : (W d <<< (3 : Nat)) + 4672#64 = W (0x1240 + 8 * d) := by
    rw [hsh8, bv_ofNat_add]; congr 1; omega
  have hdig_addr2 : (W d <<< (3 : Nat)) + 4096#64 + 576#64 = W (0x1240 + 8 * d) := by
    rw [hsh8, bv_ofNat_add, bv_ofNat_add]; congr 1; omega
  have hdig_val : s.getMem (W (0x1240 + 8 * d)) = W ((ownerDigits gd r ow).getD d 0) := by
    have := henv.digs d hdig_lt
    rwa [show ADDR_BGS_DIGS = W 0x1240 from rfl, bv_ofNat_add] at this
  have hcap_val : (s.getMem (W (Survive.roundCap gd.pos.U ow r)) >>> ((W d <<< (3 : Nat)).toNat % 64)) &&& 255#64 =
      W (CodeW.capAt gd.pos.U ow r d) := cap_word_extract henv.ro hr hd4
  have hedge_val : (extractByte (s.getMem (W (Survive.roundCap gd.pos.U ow r))) 7).zeroExtend 64 = W (1 + ftsEdgeOff r) :=
    edge_byte_extract henv.ro hr
  have hslot_val : (((extractByte (s.getMem (W (Survive.roundCap gd.pos.U ow r))) 7).zeroExtend 64 + W d) <<< (5 : Nat)) + 8192#64 =
      W (slotA (1 + ftsEdgeOff r + d)) := by
    rw [hedge_val, bv_ofNat_add, shl_nat, bv_ofNat_add]; unfold slotA; congr 1; omega
  have hsib_val : ((if decide (ow = gd.owner r) then W (gd.ch.leaf r) else -1#64) >>>
      ((W (roundL r - 1) - W d).toNat % 64)) ^^^ 1#64 = W (sibOf (decide (ow = gd.owner r)) r d (gd.ch.leaf r)) := by
    have hsub : (W (roundL r - 1) - W d).toNat % 64 = roundL r - 1 - d := by
      rw [bv_ofNat_sub (by omega) (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    unfold sibOf
    cases decide (ow = gd.owner r)
    · simp only [Bool.false_eq_true, ite_false]
      rw [show (-1#64 : Word) = W (2 ^ 64 - 1) from rfl, shr_nat _ (by decide), bv_xor_one (lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))]
    · simp only [ite_true]
      rw [shr_nat _ (by omega), bv_xor_one (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  have hs4_val : (2#64 <<< ((W d).toNat % 64)) = W (2 ^ (d + 1)) := by
    rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), shl_nat]
    congr 1; rw [pow_succ, Nat.mul_comm]
  have hhdr_val : ((W r <<< (12 : Nat)) + (W d <<< (28 : Nat))) + 768#64 = W (0x300 + r * 4096 + d * 2 ^ 28) := by
    rw [shl_nat, shl_nat, bv_ofNat_add, bv_ofNat_add]; congr 1; omega
  have hok : (levelCL gd r ow dst d inp st g).Ok := by
    refine ⟨hr, hd4, h2d, dig_le_cap gd hr (lt_of_lt_of_le hd (capsAt_len_ge_roundL _ _ _ hr)),
      capAt_le_17 _ _ _ _, hin8, hst8, by dsimp [levelCL]; omega, ?_, ?_,
      by dsimp [levelCL]; unfold slotA; omega, by dsimp [levelCL]; unfold slotA; omega,
      by dsimp [levelCL]; omega, ?_, by dsimp [levelCL]; unfold slotA; omega, ?_,
      by dsimp [levelCL]; unfold slotA; right; omega, ?_,
      sibOf_lt_pow64 _ _ _ _ (by omega), bgsWord1_lt _ _ _⟩
    · dsimp [levelCL]; unfold levelOut; split_ifs <;> omega
    · dsimp [levelCL]; unfold levelOut; split_ifs with hc0
      · rcases hc0 with rfl | rfl
        · have hp1 : ownerPairs r = 1 := by
            unfold ownerPairs; split_ifs with h0
            · exfalso; have := hd0 h0; omega
            · rfl
          omega
        · have h3 := hd0 rfl; subst h3; have : ownerPairs 0 = 8 := rfl; omega
      · omega
    · dsimp [levelCL]; unfold levelOut; split_ifs <;> omega
    · dsimp [levelCL]; unfold levelOut; split_ifs with hc0
      · have hio' := hio hc0
        rcases hc0 with rfl | rfl
        · have hp1 : ownerPairs r = 1 := by
            unfold ownerPairs; split_ifs with h0
            · exfalso; have := hd0 h0; omega
            · rfl
          omega
        · have h3 := hd0 rfl; subst h3; have : ownerPairs 0 = 8 := rfl; omega
      · right; omega
    · dsimp [levelCL]; unfold levelOut slotA; split_ifs <;> right <;> omega
  let s0 := s
  have ms0 : ∀ a, s0.getMem a = s.getMem a := fun _ => rfl
  have x5_s0 : s0.getReg .x5 = 0x4000#64 := h5
  have hs0b : Steps im s0 29 29 (bLV0b.res.toState s0) := symRun_sound bLV0b hC s0 hpc (by
    ev [bLV0b.res, ms0, x5_s0, henv.m_d, henv.m_r, henv.m_cap, henv.m_lf, henv.m_dmax,
      show (3#64).toNat % 64 = 3 from rfl, hdig_addr, hdig_addr2, bv_ofNat_add]
    exact ⟨by omega, av1 (by omega), av8 (by omega) (by omega), av8 (by omega) (by omega),
      by decide, by decide, by decide, by decide, by decide⟩)
  let t0a := bLV0b.res.toState s0
  have f0a : Fr allClob [] s t0a := frR rfl rfl _
  have hs0m : Steps im t0a 2 2 (bLV0M.res.toState t0a) := blkA1 bLV0M hA1 (by decide) rfl rfl (by
    ev [t0a, bLV0b.res, bLV0M.res, x5_s0]; decide)
  let t0 := bLV0M.res.toState t0a
  have f0m : Fr [.x18] [] t0a t0 := frR rfl rfl _
  have f0 : Fr allClob [] s t0 := f0a.trans (f0m.weaken (by decide) (by simp [Sub]))
  have hs0' : Steps im s 31 31 t0 := hs0b.trans hs0m
  have hregs_base : ∀ {u : MachineState},
      u.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow) → u.getReg .x9 = W inp →
      u.getReg .x18 = W (levelOut r d dst ow) → u.getReg .x19 = W 0 →
      u.getReg .x20 = W (2 ^ (d + 1)) → u.getReg .x21 = W st → u.getReg .x22 = W 0 →
      u.getReg .x23 = W (0x300 + r * 4096 + d * 2 ^ 28) →
      u.getReg .x24 = W (sibOf (decide (ow = gd.owner r)) r d (gd.ch.leaf r)) →
      u.getReg .x25 = W (slotA (1 + ftsEdgeOff r + d)) →
      u.getReg .x26 = W (CodeW.capAt gd.pos.U ow r d) →
      u.getReg .x27 = W ((ownerDigits gd r ow).getD d 0) →
      (levelCL gd r ow dst d inp st g).Regs u 0 := by
    intro u a8 a9 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27
    exact ⟨a8, by simpa [levelCL] using a9, by simpa [levelCL] using a18, a19, a20, a21,
      by simp [levelCL, CL.flag, hfl]; exact a22, a23, by simp only [levelCL, Nat.zero_le, ite_true]; exact a24, a25, a26, a27⟩
  have t0_8 : t0.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow) := (f0m.1 .x8 (by decide)).trans (by ev [t0a, bLV0b.res, show s0.getReg .x8 = s.getReg .x8 from rfl, h8])
  have t0_9 : t0.getReg .x9 = W inp := (f0m.1 .x9 (by decide)).trans (by ev [t0a, bLV0b.res, show s0.getReg .x9 = s.getReg .x9 from rfl, h9])
  have mr0 : s.getMem (0x4000#64 + 1280#64) = W r := henv.m_r
  have mcap0 : s.getMem (0x4000#64 + 1288#64) = W (Survive.roundCap gd.pos.U ow r) := henv.m_cap
  have mlf0 : s.getMem (0x4000#64 + 1296#64) = (if decide (ow = gd.owner r) then W (gd.ch.leaf r) else -1) := henv.m_lf
  have md0 : s.getMem (0x4000#64 + 1328#64) = W d := henv.m_d
  have mdmax0 : s.getMem (0x4000#64 + 1336#64) = W (roundL r - 1) := henv.m_dmax
  have t0_18 : t0.getReg .x18 = W (ownerBase dst r ow) := by
    ev [t0, bLV0M.res, show t0a.getReg .x5 = 0x4000#64 from by ev [t0a, bLV0b.res, x5_s0]]
    exact (f0a.2 _ (by simp)).trans henv.m_dst
  have t0_19 : t0.getReg .x19 = W 0 := (f0m.1 .x19 (by decide)).trans rfl
  have t0_20 : t0.getReg .x20 = W (2 ^ (d + 1)) := (f0m.1 .x20 (by decide)).trans (by ev [t0a, bLV0b.res, ms0, x5_s0, md0]; exact hs4_val)
  have t0_21 : t0.getReg .x21 = W st := (f0m.1 .x21 (by decide)).trans (by ev [t0a, bLV0b.res, show s0.getReg .x21 = s.getReg .x21 from rfl, h21])
  have t0_22 : t0.getReg .x22 = W 0 := (f0m.1 .x22 (by decide)).trans rfl
  have t0_23 : t0.getReg .x23 = W (0x300 + r * 4096 + d * 2 ^ 28) :=
    (f0m.1 .x23 (by decide)).trans (by
      ev [t0a, bLV0b.res, ms0, x5_s0, mr0, md0, show (12#64).toNat % 64 = 12 from rfl, show (28#64).toNat % 64 = 28 from rfl]
      exact hhdr_val)
  have t0_24 : t0.getReg .x24 = W (sibOf (decide (ow = gd.owner r)) r d (gd.ch.leaf r)) :=
    (f0m.1 .x24 (by decide)).trans (by ev [t0a, bLV0b.res, ms0, x5_s0, mlf0, mdmax0, md0]; exact hsib_val)
  have t0_25 : t0.getReg .x25 = W (slotA (1 + ftsEdgeOff r + d)) :=
    (f0m.1 .x25 (by decide)).trans (by
      ev [t0a, bLV0b.res, ms0, x5_s0, UnOp.eval, LoadKind.fromWord, mcap0, md0, show (5#64).toNat % 64 = 5 from rfl]
      exact hslot_val)
  have t0_26 : t0.getReg .x26 = W (CodeW.capAt gd.pos.U ow r d) :=
    (f0m.1 .x26 (by decide)).trans (by ev [t0a, bLV0b.res, ms0, x5_s0, mcap0, md0, show (3#64).toNat % 64 = 3 from rfl]; exact hcap_val)
  have t0_27 : t0.getReg .x27 = W ((ownerDigits gd r ow).getD d 0) :=
    (f0m.1 .x27 (by decide)).trans (by ev [t0a, bLV0b.res, ms0, x5_s0, md0, show (3#64).toNat % 64 = 3 from rfl, hdig_addr, hdig_addr2]; exact hdig_val)
  have t0_pc : t0.pc = if d = 0 then 0x295c#64 else 0x27cc#64 := by
    ev [t0, bLV0M.res, show t0a.getReg .x6 = W d from by ev [t0a, bLV0b.res, ms0, x5_s0, md0]]
    by_cases h : d = 0
    · subst h; decide
    · rw [if_neg h, if_neg (by rw [beq_iff_eq, ofNat_inj (by omega) (by decide)]; exact h)]
  by_cases hd_zero : d = 0
  · rw [if_pos hd_zero] at t0_pc
    refine ⟨t0, 31, by decide, hs0', t0_pc, hok, hregs_base t0_8 t0_9 ?_ t0_19 t0_20 t0_21 t0_22 t0_23 t0_24 t0_25 t0_26 t0_27, f0⟩
    rw [levelOut, if_pos (Or.inl hd_zero)]; exact t0_18
  · rw [if_neg hd_zero] at t0_pc
    have hs1 : Steps im t0 1 1 (bLV1M.res.toState t0) := blkA1 bLV1M hA1 (by decide) rfl t0_pc trivial
    let t1 := bLV1M.res.toState t0
    have f1 : Fr [] [] t0 t1 := frR rfl rfl _
    have t1_pc : t1.pc = if r = 0 then 0x295c#64 else 0x27d0#64 := by
      ev [t1, bLV1M.res, show t0.getReg .x7 = W r from (f0m.1 .x7 (by decide)).trans (by ev [t0a, bLV0b.res, ms0, x5_s0, mr0])]
      by_cases h : r = 0
      · subst h; decide
      · rw [if_neg h, if_neg (by rw [beq_iff_eq, ofNat_inj (by omega) (by decide)]; exact h)]
    by_cases hr_zero : r = 0
    · rw [if_pos hr_zero] at t1_pc
      refine ⟨t1, 32, by decide, hs0'.trans hs1, t1_pc, hok, hregs_base t0_8 t0_9 ?_ t0_19 t0_20 t0_21 t0_22 t0_23 t0_24 t0_25 t0_26 t0_27,
        f0.trans (f1.weaken (by decide) (by simp [Sub]))⟩
      rw [levelOut, if_pos (Or.inr hr_zero)]; exact t0_18
    · rw [if_neg hr_zero] at t1_pc
      have hs2 : Steps im t1 3 3 (bLV2M.res.toState t1) := blkA1 bLV2M hA1 (by decide) rfl t1_pc trivial
      let t2 := bLV2M.res.toState t1
      have f2 : Fr [.x18] [] t1 t2 := frR rfl rfl _
      have kp2 : ∀ reg, reg ∉ [Reg.x18] → t2.getReg reg = t0.getReg reg := fun reg hr' =>
        (f2.1 reg hr').trans (f1.1 reg (by simp))
      refine ⟨t2, 35, by decide, (hs0'.trans hs1).trans hs2, rfl, hok, hregs_base
        ((kp2 .x8 (by decide)).trans t0_8) ((kp2 .x9 (by decide)).trans t0_9) ?_
        ((kp2 .x19 (by decide)).trans t0_19) ((kp2 .x20 (by decide)).trans t0_20)
        ((kp2 .x21 (by decide)).trans t0_21) ((kp2 .x22 (by decide)).trans t0_22)
        ((kp2 .x23 (by decide)).trans t0_23) ((kp2 .x24 (by decide)).trans t0_24)
        ((kp2 .x25 (by decide)).trans t0_25) ((kp2 .x26 (by decide)).trans t0_26)
        ((kp2 .x27 (by decide)).trans t0_27),
        f0.trans ((f1.weaken (by decide) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub])))⟩
      rw [levelOut, if_neg (by omega)]; rfl
theorem disp_run (hW : CodeAt im 0x33a4 ownerHoleW) (hA2 : CodeAt im 0x295c ownerHoleA2) {gd : Item} {r ow dst d : Nat}
    (hr : r < 15) (hd : d < roundL r) (hd0' : r = 0 → d = 3) (hpc : s.pc = 0x29d0#64) (henv : Env s gd r ow dst d)
    (h8 : s.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow))
    (h20 : s.getReg .x20 = W (2 ^ (d + 1)))
    (h22 : s.getReg .x22 = W 0)
    (h23 : s.getReg .x23 = W (0x300 + r * 4096 + d * 2 ^ 28)) :
    if d = 0 ∨ (r = 0 ∧ d = 3) then
      ∃ t k, k ≤ 7 ∧ Steps im s k k t ∧ t.pc = 0x4d1c#64 ∧ Fr allClob [] s t
    else
      ∃ t, Steps im s 13 13 t ∧ t.pc = 0x33f0#64 ∧
        t.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow) ∧
        t.getReg .x18 = W 0x5c400 ∧ t.getReg .x19 = W 0 ∧ t.getReg .x20 = W (2 ^ d) ∧
        t.getReg .x21 = W 0x5c200 ∧
        t.getReg .x23 = W (0x500 + r * 4096 + d * 2 ^ 28) ∧ Fr allClob [] s t := by
  have hrl : roundL r ≤ 4 := by unfold roundL; split_ifs <;> omega
  have hd4 : d < 4 := by omega
  have hs0 : Steps im s 2 2 (bD0a.res.toState s) := blkA2 bD0a hA2 (by decide) rfl hpc trivial
  let t0 := bD0a.res.toState s
  have f0 : Fr [.x5] [] s t0 := frR rfl rfl _
  have p0 : t0.pc = 0x29d8#64 := by ev [t0, bD0a.res, h22]; decide
  have x5_0 : t0.getReg .x5 = 0x4000#64 := rfl
  have hs1 : Steps im t0 3 3 (bD1.res.toState t0) := blkA2 bD1 hA2 (by decide) rfl p0 (by ev [bD1.res, x5_0]; decide)
  let t1 := bD1.res.toState t0
  have f1 : Fr [.x6, .x7] [] t0 t1 := frR rfl rfl _
  have p1 : t1.pc = if d = 0 then 0x2a00#64 else 0x29e4#64 := by
    ev [t1, bD1.res, x5_0, show t0.getMem (0x4000#64 + 1328#64) = W d from (f0.2 _ (by simp)).trans henv.m_d]
    by_cases h : d = 0
    · subst h; decide
    · rw [if_neg h, if_neg (by rw [beq_iff_eq, ofNat_inj (by omega) (by decide)]; exact h)]
  have f01 : Fr allClob [] s t1 :=
    (f0.weaken (by decide) (by simp [Sub])).trans (f1.weaken (by decide) (by simp [Sub]))
  split_ifs with hstop
  · by_cases hd0 : d = 0
    · rw [if_pos hd0] at p1
      have hsTr : Steps im t1 1 1 (bTrEx.res.toState t1) := blkA2 bTrEx hA2 (by decide) rfl p1 trivial
      have fTr : Fr [] [] t1 (bTrEx.res.toState t1) := frR rfl rfl _
      exact ⟨_, 6, by decide, (hs0.trans hs1).trans hsTr, rfl, f01.trans (fTr.weaken (by decide) (by simp [Sub]))⟩
    · have hr0 : r = 0 := by omega
      rw [if_neg hd0] at p1
      have hs2 : Steps im t1 1 1 (bD2.res.toState t1) := blkA2 bD2 hA2 (by decide) rfl p1 trivial
      let t2 := bD2.res.toState t1
      have f2 : Fr [] [] t1 t2 := frR rfl rfl _
      have p2 : t2.pc = 0x2a00#64 := by
        ev [t2, bD2.res, show t1.getReg .x7 = W r from by ev [t1, bD1.res, x5_0, show t0.getMem (0x4000#64 + 1280#64) = W r from (f0.2 _ (by simp)).trans henv.m_r]]
        subst hr0; decide
      have hsTr : Steps im t2 1 1 (bTrEx.res.toState t2) := blkA2 bTrEx hA2 (by decide) rfl p2 trivial
      have fTr : Fr [] [] t2 (bTrEx.res.toState t2) := frR rfl rfl _
      exact ⟨_, 7, le_rfl, ((hs0.trans hs1).trans hs2).trans hsTr, rfl,
        (f01.trans (f2.weaken (by decide) (by simp [Sub]))).trans (fTr.weaken (by decide) (by simp [Sub]))⟩
  · have hd0 : d ≠ 0 := by omega
    have hr0 : r ≠ 0 := fun h => by have := hd0' h; omega
    rw [if_neg hd0] at p1
    have hs2 : Steps im t1 1 1 (bD2.res.toState t1) := blkA2 bD2 hA2 (by decide) rfl p1 trivial
    let t2 := bD2.res.toState t1
    have f2 : Fr [] [] t1 t2 := frR rfl rfl _
    have p2 : t2.pc = 0x29e8#64 := by
      ev [t2, bD2.res, show t1.getReg .x7 = W r from by ev [t1, bD1.res, x5_0, show t0.getMem (0x4000#64 + 1280#64) = W r from (f0.2 _ (by simp)).trans henv.m_r]]
      rw [if_neg (by rw [beq_iff_eq, ofNat_inj (by omega) (by decide)]; exact hr0)]
    have hs3a : Steps im t2 6 6 (bD3a.res.toState t2) := blkA2 bD3a hA2 (by decide) rfl p2 trivial
    let t3a := bD3a.res.toState t2
    have f3a : Fr [.x18, .x19, .x20, .x21] [] t2 t3a := frR rfl rfl _
    have hs3b : Steps im t3a 1 1 (bD3b.res.toState t3a) := blkW bD3b hW (by decide) rfl rfl trivial
    let t3 := bD3b.res.toState t3a
    have f3b : Fr [.x23] [] t3a t3 := frR rfl rfl _
    have kp2 : ∀ reg, reg ∉ [Reg.x5, .x6, .x7] → t2.getReg reg = s.getReg reg := fun reg hr' =>
      (f2.1 reg (by simp)).trans ((f1.1 reg (by intro h; simp at h; rcases h with rfl | rfl <;> exact hr' (by simp))).trans
        (f0.1 reg (by intro h; simp at h; subst h; exact hr' (by simp))))
    have h2d1 : 2 ^ (d + 1) < 2 ^ 64 := by interval_cases d <;> decide
    refine ⟨t3, (((hs0.trans hs1).trans hs2).trans hs3a).trans hs3b, rfl,
      (f3b.1 .x8 (by decide)).trans ((f3a.1 .x8 (by decide)).trans ((kp2 .x8 (by decide)).trans h8)),
      (f3b.1 .x18 (by decide)).trans rfl, (f3b.1 .x19 (by decide)).trans rfl, ?_,
      (f3b.1 .x21 (by decide)).trans rfl, ?_,
      ((f01.trans (f2.weaken (by decide) (by simp [Sub]))).trans (f3a.weaken (by decide) (by simp [Sub]))).trans
        (f3b.weaken (by decide) (by simp [Sub]))⟩
    · refine (f3b.1 .x20 (by decide)).trans ?_
      ev [t3a, bD3a.res, (kp2 .x20 (by decide)).trans h20, shr_nat 1 h2d1]
      congr 1; rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
    · ev [t3, bD3b.res, (f3a.1 .x23 (by decide)).trans ((kp2 .x23 (by decide)).trans h23), bv_ofNat_add]
      congr 1; omega
def climbWr (act : Bool) (r dst ow d : Nat) : List (Nat × Nat) :=
  [hbR, (0x4530, 0x4538), (0x5c200, 0x5c600), (ownerBase dst r ow, ownerBase dst r (ow + 1)),
   if act then (slotA (1 + edgeStart r), slotA (1 + ftsEdgeOff r + d + 1)) else (0, 0)]
def climbK (U ow r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 =>
      35 + (2 ^ (d + 1) * (47 + 21 * CodeW.capAt U ow r d) + 40) +
      if d = 0 ∨ (r = 0 ∧ d = 3) then 7
      else 13 + (2 ^ d * 56 + 6) + 4 + climbK U ow r d
def climbB (U ow r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 =>
      2 ^ (d + 1) * CodeW.capAt U ow r d +
      if d = 0 ∨ (r = 0 ∧ d = 3) then 0
      else 2 ^ d + climbB U ow r d
theorem climb_run (hW : CodeAt im 0x33a4 ownerHoleW) (hC : CodeAt im 0x3a6c ownerHoleC) (hA1 : CodeAt im 0x27b8 ownerHoleA1)
    (hA2 : CodeAt im 0x295c ownerHoleA2)
    (hmg : CodeAt im 0x2460 CODE_hash_merge_m)
    (hnd : CodeAt im 0x3924 CODE_hout_node_c1) (hch : CodeAt im 0x2ea4 CODE_run_chain)
    (hnl4 : CodeAt im 0x2d68 ownerNl4) {gd : Item} {r ow src dst : Nat}
    (hr : r < 15) (how : ow < nOwners gd.pos.U r) (hbuf : buffers r src dst) :
    ∀ (k : Nat) (cur : List Node) (s : MachineState) (inp st : Nat),
      0 < k → k ≤ roundL r → (r = 0 → k = 4) →
      s.pc = 0x3a6c#64 → s.getReg .x5 = 0x4000#64 → Env s gd r ow dst (k - 1) →
      s.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow) → s.getReg .x9 = W inp → s.getReg .x21 = W st →
      inp % 8 = 0 → st % 8 = 0 → 0x5c400 ≤ inp → inp + st * 2 ^ k + 24 ≤ 0x100000 →
      (k = 1 ∨ r = 0 → inp + st * 2 ^ k + 24 ≤ ownerBase dst r ow ∨ ownerBase dst r (ow + 1) ≤ inp) →
      (∀ j < 2 ^ k, Nd s (inp + st * j) (cur.getD j 0)) →
      Run im s (ftsClimbM gd.pos.U gd.pos.nat r ow (gd.ch.leaf r) (ownerDigits gd r ow) k cur)
        (climbK gd.pos.U ow r k) (climbB gd.pos.U ow r k) fun t res =>
          t.pc = 0x4d1c#64 ∧
          Fr allClob (climbWr (decide (ow = gd.owner r)) r dst ow (k - 1)) s t ∧
          res.1.length = (if r = 0 then 16 else 2) ∧
          Arr t (ownerBase dst r ow) (if r = 0 then 16 else 2) (fun j => res.1.getD j 0) ∧
          res.2.length = edgeCount r k ∧
          (ow = gd.owner r → ∀ j < edgeCount r k, Nd t (slotA (1 + edgeStart r + j)) (res.2.getD j 0)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; omega
  | succ d ih =>
    intro cur s inp st _ hk hr0 hpc h5 henv h8 h9 h21 hin8 hst8 hinlo hinhi hio hin
    have hd : d < roundL r := by omega
    have hrl : roundL r ≤ 4 := by unfold roundL; split_ifs <;> omega
    have hd4 : d < 4 := by omega
    have h2d1 : 2 ^ (d + 1) ≤ 16 := by interval_cases d <;> decide
    have hoff := off_le r hr
    obtain ⟨hob8, hobLo, hobStep, hobHi, hdstHi⟩ := ownerBase_bounds hr how hbuf
    have hd0 : r = 0 → d = 3 := fun h => by have := hr0 h; omega
    obtain ⟨t1, k1, hk1, s1, p1, ok1, rg1, f1⟩ := level_run hC hA1 hr how hbuf hd hd0 hpc h5 henv h8 h9 h21 hin8 hst8 hinlo hinhi
      (fun h => hio (by rcases h with rfl | rfl <;> simp)) (g := fun j => cur.getD j 0)
    have hfl : flagOf r d = 0 := by
      unfold flagOf; split_ifs with h
      · exfalso; rcases h with ⟨rfl, rfl⟩; simp [roundL] at hd
      · rfl
    have hin1 : InAt t1 (levelCL gd r ow dst d inp st fun j => cur.getD j 0) := by
      intro j hj
      have hnd := hin j hj
      have m := fun a => f1.2 a (by simp)
      refine ⟨(m _).trans hnd.1, (m _).trans hnd.2.1, ?_⟩
      simp only [levelCL, CL.flag, hfl, hiOf, show (0 : Nat) ≠ 1 by decide, ite_false]
      exact (m _).trans hnd.2.2
    have hcl := cl_loop hA2 hch ok1 (Nat.two_pow_pos (d + 1)) p1 rg1 hin1
    have hlf_lt : gd.ch.leaf r < 2 ^ roundL r := leaf_lt_pow gd hr
    have hwr_sub : Sub (levelCL gd r ow dst d inp st fun j => cur.getD j 0).wr
        (climbWr (decide (ow = gd.owner r)) r dst ow d) := by
      intro x hx
      simp only [CL.wr, levelCL, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hbR, by simp [climbWr], le_rfl, le_rfl⟩
      · unfold levelOut; split_ifs with hc0
        · refine ⟨(ownerBase dst r ow, ownerBase dst r (ow + 1)), by simp [climbWr], le_rfl, ?_⟩
          rcases hc0 with rfl | rfl
          · have hp1 : ownerPairs r = 1 := by
              unfold ownerPairs; split_ifs with h0
              · exfalso; have := hd0 h0; omega
              · rfl
            omega
          · have h3 := hd0 rfl; subst h3; have : ownerPairs 0 = 8 := rfl; omega
        · exact ⟨(0x5c200, 0x5c600), by simp [climbWr], le_rfl, by omega⟩
      · by_cases hact : ow = gd.owner r
        · have hsib : sibOf (decide (ow = gd.owner r)) r d (gd.ch.leaf r) < 2 ^ (d + 1) := by
            rw [decide_eq_true hact]; exact sibOf_true_lt hd hlf_lt
          simp only [hsib, ite_true]
          refine ⟨(slotA (1 + edgeStart r), slotA (1 + ftsEdgeOff r + d + 1)),
            by simp [climbWr, decide_eq_true hact], ?_, ?_⟩
          · unfold slotA edgeStart; split_ifs with h0
            · have := hd0 h0; subst h0; simp [ftsEdgeOff]; omega
            · omega
          · unfold slotA; omega
        · have hsib : ¬ sibOf (decide (ow = gd.owner r)) r d (gd.ch.leaf r) < 2 ^ (d + 1) := by
            rw [decide_eq_false hact]
            have hge := sibOf_false_ge (lf := gd.ch.leaf r) hd
            omega
          simp only [hsib, ite_false]
          exact ⟨(0, 0), by simp [climbWr, decide_eq_false hact], le_rfl, le_rfl⟩
    rw [ftsClimbM, climbK, climbB]
    have hdisj_cl : ∀ n, (bookBase ≤ n ∨ (0x1240 ≤ n ∧ n < 0x1260) ∨ (0x4500 ≤ n ∧ n < 0x4540)) →
        ∀ x ∈ (levelCL gd r ow dst d inp st fun j => cur.getD j 0).wr, n < x.1 ∨ x.2 ≤ n := by
      intro n hn x hx
      simp only [CL.wr, levelCL, List.mem_cons, List.not_mem_nil, or_false] at hx
      unfold bookBase at hn
      rcases hx with rfl | rfl | rfl
      · dsimp [hbR]; omega
      · unfold levelOut; split_ifs <;> omega
      · by_cases hs : sibOf (decide (ow = gd.owner r)) r d (gd.ch.leaf r) < 2 ^ (d + 1)
        · simp only [hs, ite_true]; unfold slotA; omega
        · simp only [hs, ite_false]; omega
    dsimp only [levelCL, CL.cap, CL.e] at hcl
    by_cases hstop : d = 0 ∨ (r = 0 ∧ d = 3)
    · rw [if_pos hstop, if_pos hstop]
      have hrun := Run.steps s1 le_rfl hcl
      refine (Run.bind (K' := 7) (B' := 0) hrun fun t2 ch ⟨hl2, p2, rg2, f2, arr2, ed2⟩ => ?_).mono
        (by omega) (by omega) fun _ _ h => h
      dsimp only; rw [if_pos hstop]
      have henv2 : Env t2 gd r ow dst d := (henv.frame f1.2 (by simp) (by simp) (by simp)).frame f2.2
        (fun n hn => hdisj_cl n (Or.inl hn)) (fun n h1 h2 => hdisj_cl n (Or.inr (Or.inl ⟨h1, h2⟩)))
        (fun n h1 h2 => hdisj_cl n (Or.inr (Or.inr ⟨h1, h2⟩)))
      have hdisp := disp_run hW hA2 hr hd hd0 p2 henv2 rg2.x8 rg2.x20 (by simpa [levelCL, CL.flag, hfl] using rg2.x22) rg2.x23
      rw [if_pos hstop] at hdisp
      obtain ⟨t3, k3, hk3, s3, p3, f3⟩ := hdisp
      have fall : Fr allClob (climbWr (decide (ow = gd.owner r)) r dst ow d) s t3 :=
        ((f1.weaken (fun _ h => h) (by simp [Sub])).trans (f2.weaken (fun _ h => h) hwr_sub)).trans
          (f3.weaken (fun _ h => h) (by simp [Sub]))
      refine (Run.steps s3 le_rfl (Run.ret ⟨p3, fall, ?_, ?_, ?_, ?_⟩)).mono (by omega) le_rfl fun _ _ h => h
      · simp only [List.length_map, hl2]
        rcases hstop with rfl | ⟨rfl, rfl⟩
        · have hrn : r ≠ 0 := fun h0 => by have := hd0 h0; omega
          simp [hrn]
        · decide
      · have hout : levelOut r d dst ow = ownerBase dst r ow := by
          unfold levelOut; rcases hstop with rfl | ⟨rfl, rfl⟩ <;> simp
        have hcnt : (if r = 0 then 16 else 2) = 2 ^ (d + 1) := by
          rcases hstop with rfl | ⟨rfl, rfl⟩
          · have hrn : r ≠ 0 := fun h0 => by have := hd0 h0; omega
            simp [hrn]
          · decide
        rw [hcnt]
        intro j hj
        have hnd := (arr2 j hj).frame f3.2 (by dsimp [levelCL]; rw [hout]; omega) (by simp)
        dsimp only [levelCL] at hnd
        rw [hout] at hnd
        simpa [List.getD_eq_getElem?_getD, hl2, hj] using hnd
      · simp only [List.length_singleton, edgeCount]
        rcases hstop with rfl | ⟨rfl, rfl⟩
        · have hrn : r ≠ 0 := fun h0 => by have := hd0 h0; omega
          simp [hrn]
        · decide
      · intro hact j hj
        have hec : edgeCount r (d + 1) = 1 := by
          unfold edgeCount; rcases hstop with rfl | ⟨rfl, rfl⟩
          · have hrn : r ≠ 0 := fun h0 => by have := hd0 h0; omega
            simp [hrn]
          · decide
        obtain rfl : j = 0 := by omega
        have hslot : slotA (1 + edgeStart r + 0) = slotA (1 + ftsEdgeOff r + d) := by
          unfold edgeStart; rcases hstop with rfl | ⟨rfl, rfl⟩
          · have hrn : r ≠ 0 := fun h0 => by have := hd0 h0; omega
            simp [hrn]
          · rfl
        rw [hslot]
        have hsib : sibOf (decide (ow = gd.owner r)) r d (gd.ch.leaf r) < 2 ^ (d + 1) := by
          rw [decide_eq_true hact]; exact sibOf_true_lt hd hlf_lt
        have hnd := (ed2 hsib).frame f3.2 (by dsimp [levelCL]; unfold slotA; omega) (by simp)
        simp only [sibOf, decide_eq_true hact, ite_true] at hnd
        exact hnd
    · rw [if_neg hstop, if_neg hstop]
      have hd1 : 1 ≤ d := by omega
      have hr1 : 1 ≤ r := by
        by_contra h0
        have hr0' : r = 0 := by omega
        exact hstop (Or.inr ⟨hr0', hd0 hr0'⟩)
      have hrun := Run.steps s1 le_rfl hcl
      refine (Run.bind (K' := 13 + (2 ^ d * 56 + 6) + 4 + climbK gd.pos.U ow r d)
        (B' := 2 ^ d + climbB gd.pos.U ow r d) hrun fun t2 ch ⟨hl2, p2, rg2, f2, arr2, ed2⟩ => ?_).mono
        (by omega) (by omega) fun _ _ h => h
      dsimp only; rw [if_neg hstop]
      have henv2 : Env t2 gd r ow dst d := (henv.frame f1.2 (by simp) (by simp) (by simp)).frame f2.2
        (fun n hn => hdisj_cl n (Or.inl hn)) (fun n h1 h2 => hdisj_cl n (Or.inr (Or.inl ⟨h1, h2⟩)))
        (fun n h1 h2 => hdisj_cl n (Or.inr (Or.inr ⟨h1, h2⟩)))
      have hdisp := disp_run hW hA2 hr hd hd0 p2 henv2 rg2.x8 rg2.x20 (by simpa [levelCL, CL.flag, hfl] using rg2.x22) rg2.x23
      rw [if_neg hstop] at hdisp
      obtain ⟨t3, s3, p3, r8_3, r18_3, r19_3, r20_3, r21_3, r23_3, f3⟩ := hdisp
      have harr3 : Arr t3 0x5c200 (2 ^ (d + 1)) fun j => (ch.map Prod.fst).getD j 0 := by
        have hout : levelOut r d dst ow = 0x5c200 := by unfold levelOut; rw [if_neg (by omega)]
        intro j hj
        have hnd := (arr2 j hj).frame f3.2 (by dsimp [levelCL]; rw [hout]; omega) (by simp)
        dsimp only [levelCL] at hnd
        rw [hout] at hnd
        simpa [List.getD_eq_getElem?_getD, hl2, hj] using hnd
      have hnl := nl_loop hW hmg hnd hnl4 hr1 hr hd1 hd4 harr3 p3 r8_3 r18_3 r19_3 r20_3 r21_3 r23_3
        ((f3.2 _ (by simp)).trans henv2.m_d)
      refine (Run.steps s3 le_rfl (Run.bind hnl (K' := 4 + climbK gd.pos.U ow r d) (B' := climbB gd.pos.U ow r d)
        fun t4 nxt ⟨hl4, p4, r5_4, r8_4, m4_d, arr4, f4⟩ => ?_)).mono (by omega) (by omega) fun _ _ h => h
      have hs5 : Steps im t4 4 4 (bCLIMB.res.toState t4) := blkW bCLIMB hW (by decide) rfl p4 trivial
      let t5 := bCLIMB.res.toState t4
      have f5 : Fr [.x9, .x21] [] t4 t5 := frR rfl rfl _
      have henv5 : Env t5 gd r ow dst (d - 1) := by
        have hnl_far : ∀ n, (bookBase ≤ n ∨ (0x1240 ≤ n ∧ n < 0x1260) ∨
            (0x4500 ≤ n ∧ n < 0x4520 ∨ 0x4538 ≤ n ∧ n < 0x4540)) →
            ∀ x ∈ [hbR, (0x4530, 0x4538), (0x5c400, 0x5c600)], n < x.1 ∨ x.2 ≤ n := by
          intro n hn x hx; unfold bookBase at hn
          simp [hbR] at hx; rcases hx with rfl | rfl | rfl <;> omega
        have henv4 : Env t4 gd r ow dst (d - 1) :=
          (henv2.frame f3.2 (by simp) (by simp) (by simp)).stepD f4.2 m4_d
            (fun n hn => hnl_far n (Or.inl hn))
            (fun n h1 h2 => hnl_far n (Or.inr (Or.inl ⟨h1, h2⟩)))
            (fun n hn => hnl_far n (Or.inr (Or.inr hn)))
        exact henv4.frame f5.2 (by simp) (by simp) (by simp)
      have harr5 : ∀ j < 2 ^ d, Nd t5 (0x5c400 + 32 * j) (nxt.getD j 0) :=
        fun j hj => (arr4 j hj).frame f5.2 (by omega) (by simp)
      have h2d : 2 ^ d ≤ 8 := by interval_cases d <;> decide
      have hrec := ih nxt t5 0x5c400 32 (by omega) (by omega) (fun h0 => by omega)
        rfl ((f5.1 .x5 (by decide)).trans r5_4) henv5 ((f5.1 .x8 (by decide)).trans r8_4) rfl rfl
        (by decide) (by decide) le_rfl (by omega) (fun _ => Or.inl (by omega)) harr5
      refine (Run.steps hs5 le_rfl (Run.bind hrec (K' := 0) (B' := 0) fun t6 res ⟨p6, f6, hl6, arr6, el6, ed6⟩ => ?_)).mono
        (by omega) (by omega) fun _ _ h => h
      have hsub_nl : Sub [hbR, (0x4530, 0x4538), (0x5c400, 0x5c600)]
          (climbWr (decide (ow = gd.owner r)) r dst ow d) := by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl
        · exact ⟨hbR, by simp [climbWr], le_rfl, le_rfl⟩
        · exact ⟨(0x4530, 0x4538), by simp [climbWr], le_rfl, le_rfl⟩
        · exact ⟨(0x5c200, 0x5c600), by simp [climbWr], by omega, le_rfl⟩
      have hsub_rec : Sub (climbWr (decide (ow = gd.owner r)) r dst ow (d - 1))
          (climbWr (decide (ow = gd.owner r)) r dst ow d) := by
        intro x hx; simp only [climbWr, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact ⟨hbR, by simp [climbWr], le_rfl, le_rfl⟩
        · exact ⟨(0x4530, 0x4538), by simp [climbWr], le_rfl, le_rfl⟩
        · exact ⟨(0x5c200, 0x5c600), by simp [climbWr], le_rfl, le_rfl⟩
        · exact ⟨(ownerBase dst r ow, ownerBase dst r (ow + 1)), by simp [climbWr], le_rfl, le_rfl⟩
        · split_ifs with ha
          · exact ⟨(slotA (1 + edgeStart r), slotA (1 + ftsEdgeOff r + d + 1)),
              by simp [climbWr, ha], le_rfl, by unfold slotA; omega⟩
          · exact ⟨(0, 0), by simp [climbWr, ha], le_rfl, le_rfl⟩
      have fall : Fr allClob (climbWr (decide (ow = gd.owner r)) r dst ow d) s t6 :=
        ((((f1.weaken (fun _ h => h) (by simp [Sub])).trans (f2.weaken (fun _ h => h) hwr_sub)).trans
          (f3.weaken (fun _ h => h) (by simp [Sub]))).trans
          ((f4.weaken (fun _ h => h) hsub_nl).trans (f5.weaken (by decide) (by simp [Sub])))).trans
          (f6.weaken (fun _ h => h) hsub_rec)
      refine Run.ret ⟨p6, fall, hl6, arr6, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton, el6, edgeCount, if_neg (show r ≠ 0 by omega), Nat.sub_zero]
      · intro hact j hj
        have hrn : r ≠ 0 := by omega
        simp only [edgeCount, hrn, ite_false, Nat.sub_zero] at hj ⊢
        rw [getD_push, el6]; simp only [edgeCount, hrn, ite_false, Nat.sub_zero]
        by_cases hlt : j < d
        · rw [if_pos hlt]
          exact ed6 hact j (by simp [edgeCount, hrn, hlt])
        · have hjd : j = d := by omega
          rw [if_neg hlt, if_pos hjd, hjd]
          have hsib : sibOf (decide (ow = gd.owner r)) r d (gd.ch.leaf r) < 2 ^ (d + 1) := by
            rw [decide_eq_true hact]; exact sibOf_true_lt hd hlf_lt
          have hnd2 := ed2 hsib
          have hslot : slotA (1 + edgeStart r + d) = slotA (1 + ftsEdgeOff r + d) := by
            unfold edgeStart; rw [if_neg hrn]
          rw [hslot]
          have hnd5 := ((hnd2.frame f3.2 (by unfold slotA; omega) (by simp)).frame
            f4.2 (by unfold slotA; omega) (by intro x hx; simp [hbR] at hx; rcases hx with rfl | rfl | rfl <;> (unfold slotA; omega))).frame
            f5.2 (by unfold slotA; omega) (by simp)
          have hnd6 := hnd5.frame f6.2 (by unfold slotA; omega) (by
            intro x hx; simp only [climbWr, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl
            · dsimp [hbR]; unfold slotA; omega
            · unfold slotA; omega
            · unfold slotA; omega
            · unfold slotA; omega
            · split_ifs <;> (unfold slotA; omega))
          simp only [sibOf, decide_eq_true hact, ite_true] at hnd6
          exact hnd6
structure Saved (s0 t : MachineState) : Prop where
  m1 : t.getMem 0xf9fff8#64 = s0.getReg .x1
  m8 : t.getMem 0xf9fff0#64 = s0.getReg .x8
  m9 : t.getMem 0xf9ffe8#64 = s0.getReg .x9
  m18 : t.getMem 0xf9ffe0#64 = s0.getReg .x18
  m19 : t.getMem 0xf9ffd8#64 = s0.getReg .x19
  m20 : t.getMem 0xf9ffd0#64 = s0.getReg .x20
  m21 : t.getMem 0xf9ffc8#64 = s0.getReg .x21
  m22 : t.getMem 0xf9ffc0#64 = s0.getReg .x22
  m23 : t.getMem 0xf9ffb8#64 = s0.getReg .x23
  m24 : t.getMem 0xf9ffb0#64 = s0.getReg .x24
  m25 : t.getMem 0xf9ffa8#64 = s0.getReg .x25
  m26 : t.getMem 0xf9ffa0#64 = s0.getReg .x26
  m27 : t.getMem 0xf9ff98#64 = s0.getReg .x27
theorem Saved.frame {s0 s t : MachineState} {rs : List (Nat × Nat)} (h : Saved s0 s)
    (hm : MemEqOutside rs s t) (hdisj : ∀ n, 0xf9ff98 ≤ n → n < 0xfa0000 → ∀ x ∈ rs, n < x.1 ∨ x.2 ≤ n) :
    Saved s0 t :=
  ⟨(mem_nat hm (by decide) (hdisj 0xf9fff8 (by decide) (by decide))).trans h.m1,
   (mem_nat hm (by decide) (hdisj 0xf9fff0 (by decide) (by decide))).trans h.m8,
   (mem_nat hm (by decide) (hdisj 0xf9ffe8 (by decide) (by decide))).trans h.m9,
   (mem_nat hm (by decide) (hdisj 0xf9ffe0 (by decide) (by decide))).trans h.m18,
   (mem_nat hm (by decide) (hdisj 0xf9ffd8 (by decide) (by decide))).trans h.m19,
   (mem_nat hm (by decide) (hdisj 0xf9ffd0 (by decide) (by decide))).trans h.m20,
   (mem_nat hm (by decide) (hdisj 0xf9ffc8 (by decide) (by decide))).trans h.m21,
   (mem_nat hm (by decide) (hdisj 0xf9ffc0 (by decide) (by decide))).trans h.m22,
   (mem_nat hm (by decide) (hdisj 0xf9ffb8 (by decide) (by decide))).trans h.m23,
   (mem_nat hm (by decide) (hdisj 0xf9ffb0 (by decide) (by decide))).trans h.m24,
   (mem_nat hm (by decide) (hdisj 0xf9ffa8 (by decide) (by decide))).trans h.m25,
   (mem_nat hm (by decide) (hdisj 0xf9ffa0 (by decide) (by decide))).trans h.m26,
   (mem_nat hm (by decide) (hdisj 0xf9ff98 (by decide) (by decide))).trans h.m27⟩
theorem pos_nat_lt40 (p : HTPos) : p.nat < 2 ^ 40 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt; have h1 : p.lf1.val < 992 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt; have h3 : p.lf3.val < 412 := p.lf3.isLt
  unfold HTPos.nat; omega
theorem bgsWord1_eq_add {pos ow : Nat} (hp : pos < 2 ^ 40) (ho : ow < 2 ^ 16) :
    W pos + (W ow <<< (48 : Nat)) = W (bgsWord1 pos 0 ow) := by
  rw [shl_nat, bv_ofNat_add]
  unfold bgsWord1
  rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt ho]
  congr 1
theorem entry_run (hc : CodeAt im 0x4ac4 ownerCode) {gd : Item} {r ow src dst : Nat}
    (hr : r < 15) (how : ow < nOwners gd.pos.U r)
    (hpc : s.pc = 0x4ac4#64) (hsp : s.getReg .x2 = 0xfa0000#64) (hpos : s.getMem 0x10e0#64 = W gd.pos.nat)
    (h10 : s.getReg .x10 = W r) (h11 : s.getReg .x11 = W ow) (h12 : s.getReg .x12 = W src)
    (h13 : s.getReg .x13 = (if decide (ow = gd.owner r) then W (gd.ch.leaf r) else -1))
    (h14 : s.getReg .x14 = W (ownerBase dst r ow)) (h15 : s.getReg .x15 = W (Survive.roundCap gd.pos.U ow r)) :
    ∃ t, Steps im s 24 24 t ∧ t.pc = (if r = 14 then 0x4348#64 else pcO 24) ∧
      t.getReg .x2 = 0xfa0000#64 ∧ t.getReg .x5 = 0x4000#64 ∧ t.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow) ∧
      t.getReg .x10 = W r ∧ t.getReg .x11 = W ow ∧ t.getReg .x12 = W src ∧
      t.getReg .x13 = (if decide (ow = gd.owner r) then W (gd.ch.leaf r) else -1) ∧
      t.getReg .x14 = W (ownerBase dst r ow) ∧ t.getReg .x15 = W (Survive.roundCap gd.pos.U ow r) ∧
      t.getMem 0x4500#64 = W r ∧ t.getMem 0x4508#64 = W (Survive.roundCap gd.pos.U ow r) ∧
      t.getMem 0x4510#64 = (if decide (ow = gd.owner r) then W (gd.ch.leaf r) else -1) ∧
      t.getMem 0x4518#64 = W (ownerBase dst r ow) ∧
      Saved s t ∧ Fr allClob [(0x4500, 0x4520), (0xf9ff98, 0xfa0000)] s t := by
  have how16 : ow < 2 ^ 16 := lt_of_lt_of_le how ((nOwners_cap gd.pos r).1.trans (by unfold nCap; split_ifs <;> decide))
  have hs0 : Steps im s 24 24 (bE0.res.toState s) := blk bE0 hc (by decide) hpc (by
    ev [bE0.res, hsp]; decide)
  let t := bE0.res.toState s
  have hm : MemEqOutside [(0x4500, 0x4520), (0xf9ff98, 0xfa0000)] s t := by
    intro x hx
    have h1 := hx _ (List.mem_cons_self ..)
    have h2 := hx _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    dsimp only at h1 h2
    have ne1 (a : Word) (ha : 0x4500 ≤ a.toNat ∧ a.toNat < 0x4520) : x ≠ a := by rintro rfl; omega
    have ne2 (a : Word) (ha : 0xf9ff98 ≤ a.toNat ∧ a.toNat < 0xfa0000) : x ≠ a := by rintro rfl; omega
    rw [show t.getMem x = memEval s bE0.res.st.mem x from rfl, memEval_eq_of_ne]
    intro kv hkv
    simp only [bE0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp]
    all_goals first | exact ne1 _ (by decide) | exact ne2 _ (by decide)
  have hmem_at : ∀ (a : Word), t.getMem a = memEval s bE0.res.st.mem a := fun _ => rfl
  refine ⟨t, hs0, ?_, by ev [t, bE0.res, hsp], rfl, ?_, by ev [t, bE0.res, h10], by ev [t, bE0.res, h11],
    by ev [t, bE0.res, h12], by ev [t, bE0.res, h13], by ev [t, bE0.res, h14], by ev [t, bE0.res, h15],
    ?_, ?_, ?_, ?_, ?_, ⟨SymState.regsPreserved rfl s _, hm⟩⟩
  · ev [t, bE0.res, h10]
    by_cases h : r = 14
    · subst h; decide
    · rw [if_neg h, if_neg (by rw [beq_iff_eq, ofNat_inj (by omega) (by decide)]; exact h)]; rfl
  · ev [t, bE0.res, hpos, h11, show (48#64).toNat % 64 = 48 from rfl]
    exact bgsWord1_eq_add (pos_nat_lt40 gd.pos) how16
  · rw [hmem_at]; simp [bE0.res, memEval, Addr.eval, E.eval, h10]
  · rw [hmem_at]; simp [bE0.res, memEval, Addr.eval, E.eval, h15]
  · rw [hmem_at]; simp [bE0.res, memEval, Addr.eval, E.eval, h13]
  · rw [hmem_at]; simp [bE0.res, memEval, Addr.eval, E.eval, h14]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [hmem_at]; simp [bE0.res, memEval, Addr.eval, E.eval, hsp])
theorem exit_run (hex : CodeAt im 0x4d1c ownerEx) {s0 u : MachineState}
    (hpc : u.pc = 0x4d1c#64) (hsp : u.getReg .x2 = 0xfa0000#64) (h1 : s0.getReg .x1 = pc 71)
    (hkeep : RegsPreserved allClob s0 u) (hsav : Saved s0 u) :
    ∃ t, Steps im u 14 14 t ∧ t.pc = pc 71 ∧ RegsPreserved callerClob s0 t ∧ ∀ a, t.getMem a = u.getMem a := by
  have hs1 : Steps im u 14 14 (bEX.res.toState u) := symRun_sound bEX hex u hpc (by
    simp only [Result.obligs,bEX.res,Oblig.all]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    rotate_left 13
    · change u.getMem (u.getReg .x2 - 8) = 0x1984
      rw [hsp]
      exact hsav.m1.trans (h1.trans (by decide))
    all_goals simp only [Oblig.holds,Addr.eval,E.eval,hsp]; decide)
  let t := bEX.res.toState u
  have hex_keep : RegsPreserved [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u t :=
    SymState.regsPreserved rfl u _
  refine ⟨t, hs1, ?_, ?_, fun _ => rfl⟩
  · ev [t, bEX.res, hsp]
    rw [show (0xfa0000#64 + 18446744073709551608#64 : Word) = 0xf9fff8#64 by decide, hsav.m1, h1]
    decide
  · intro reg hreg
    cases reg with
    | x0 => rfl
    | x2 => exact (hex_keep .x2 (by decide)).trans (hkeep .x2 (by decide))
    | x3 => exact (hex_keep .x3 (by decide)).trans (hkeep .x3 (by decide))
    | x4 => exact (hex_keep .x4 (by decide)).trans (hkeep .x4 (by decide))
    | x8 => ev [t, bEX.res, hsp]; rw [show (0xfa0000#64 + 18446744073709551600#64 : Word) = 0xf9fff0#64 by decide]; exact hsav.m8
    | x9 => ev [t, bEX.res, hsp]; rw [show (0xfa0000#64 + 18446744073709551592#64 : Word) = 0xf9ffe8#64 by decide]; exact hsav.m9
    | x18 => ev [t, bEX.res, hsp]; rw [show (0xfa0000#64 + 18446744073709551584#64 : Word) = 0xf9ffe0#64 by decide]; exact hsav.m18
    | x19 => ev [t, bEX.res, hsp]; rw [show (0xfa0000#64 + 18446744073709551576#64 : Word) = 0xf9ffd8#64 by decide]; exact hsav.m19
    | x20 => ev [t, bEX.res, hsp]; rw [show (0xfa0000#64 + 18446744073709551568#64 : Word) = 0xf9ffd0#64 by decide]; exact hsav.m20
    | x21 => ev [t, bEX.res, hsp]; rw [show (0xfa0000#64 + 18446744073709551560#64 : Word) = 0xf9ffc8#64 by decide]; exact hsav.m21
    | x22 => ev [t, bEX.res, hsp]; rw [show (0xfa0000#64 + 18446744073709551552#64 : Word) = 0xf9ffc0#64 by decide]; exact hsav.m22
    | x23 => ev [t, bEX.res, hsp]; rw [show (0xfa0000#64 + 18446744073709551544#64 : Word) = 0xf9ffb8#64 by decide]; exact hsav.m23
    | x24 => ev [t, bEX.res, hsp]; rw [show (0xfa0000#64 + 18446744073709551536#64 : Word) = 0xf9ffb0#64 by decide]; exact hsav.m24
    | x25 => ev [t, bEX.res, hsp]; rw [show (0xfa0000#64 + 18446744073709551528#64 : Word) = 0xf9ffa8#64 by decide]; exact hsav.m25
    | x26 => ev [t, bEX.res, hsp]; rw [show (0xfa0000#64 + 18446744073709551520#64 : Word) = 0xf9ffa0#64 by decide]; exact hsav.m26
    | x27 => ev [t, bEX.res, hsp]; rw [show (0xfa0000#64 + 18446744073709551512#64 : Word) = 0xf9ff98#64 by decide]; exact hsav.m27
    | _ => exact absurd (by decide) hreg
def ownerWr (act : Bool) (r dst ow : Nat) : List (Nat × Nat) :=
  [hbR, (0x4500, 0x4540), (0x5c200, 0x5c600), (ownerBase dst r ow, ownerBase dst r (ow + 1)),
   (0xf9ff98, 0xfa0000),
   if act then (slotA (1 + edgeStart r), slotA (1 + ftsEdgeOff r + roundL r)) else (0, 0),
   if act ∧ r = 14 then (slotA 0, slotA 0 + 24) else (0, 0)]
theorem mem_ownerWr_owR {act : Bool} {r dst ow : Nat} {s t : MachineState}
    (h : MemEqOutside (ownerWr act r dst ow) s t) :
    MemEqOutside (owR act r (ownerBase dst r ow) (ownerBase dst r (ow + 1)) 0xfa0000) s t := by
  intro a ha
  apply h a
  intro x hx
  simp only [ownerWr, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ha hbR (by simp [owR])
  · exact ha (0x4500, 0x4540) (by simp [owR])
  · exact ha (0x5c200, 0x5c600) (by simp [owR])
  · exact ha (ownerBase dst r ow, ownerBase dst r (ow + 1)) (by simp [owR])
  · have := ha (0xfa0000 - 144, 0xfa0000) (by simp [owR]); omega
  · cases act
    · simp only [Bool.false_eq_true, ite_false]; omega
    · simp only [ite_true]
      have := ha (slotA (1 + edgeStart r), slotA (1 + edgeStart r + wL true r)) (by simp [owR])
      have heq := edgeCount_eq r; unfold wL slotA at *; simp only [ite_true] at *; omega
  · by_cases h14 : act = true ∧ r = 14
    · rcases h14 with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      have := ha (slotA 0, slotA (wG true 14)) (by simp [owR])
      unfold wG gSlot slotA at *; simp only [ite_true] at *; omega
    · simp only [h14, ite_false]; omega
theorem ownerWr_disj_digs {gd : Item} {act : Bool} {r src dst ow : Nat} (hr : r < 15)
    (how : ow < nOwners gd.pos.U r) (hbuf : buffers r src dst) :
    ∀ n, 0x1240 ≤ n → n < 0x1260 → ∀ x ∈ ownerWr act r dst ow, n < x.1 ∨ x.2 ≤ n := by
  have := off_le r hr
  obtain ⟨_, hobLo, _, _, _⟩ := ownerBase_bounds hr how hbuf
  intro n h1 h2 x hx
  simp only [ownerWr, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp [hbR]; omega
  · omega
  · omega
  · omega
  · omega
  · split_ifs <;> (try unfold slotA) <;> omega
  · split_ifs <;> (try unfold slotA) <;> omega
theorem ownerWr_disj_saved {gd : Item} {act : Bool} {r src dst ow : Nat} (hr : r < 15)
    (how : ow < nOwners gd.pos.U r) (hbuf : buffers r src dst) :
    ∀ n, 0xf9ff98 ≤ n → n < 0xfa0000 → ∀ x ∈ climbWr act r dst ow (roundL r - 1), n < x.1 ∨ x.2 ≤ n := by
  have := off_le r hr
  obtain ⟨_, hobLo, _, hobHi, hdstHi⟩ := ownerBase_bounds hr how hbuf
  intro n h1 h2 x hx
  simp only [climbWr, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · dsimp [hbR]; omega
  · omega
  · omega
  · omega
  · split_ifs <;> (try unfold slotA) <;> omega
theorem climbWr_sub_ownerWr (act : Bool) (r dst ow : Nat) :
    Sub (climbWr act r dst ow (roundL r - 1)) (ownerWr act r dst ow) := by
  have hrl : 1 ≤ roundL r := by unfold roundL; split_ifs <;> decide
  intro x hx
  simp only [climbWr, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨hbR, by simp [ownerWr], le_rfl, le_rfl⟩
  · exact ⟨(0x4500, 0x4540), by simp [ownerWr], by omega, by omega⟩
  · exact ⟨(0x5c200, 0x5c600), by simp [ownerWr], le_rfl, le_rfl⟩
  · exact ⟨(ownerBase dst r ow, ownerBase dst r (ow + 1)), by simp [ownerWr], le_rfl, le_rfl⟩
  · cases act
    · simp only [Bool.false_eq_true, ite_false]
      exact ⟨(0, 0), by simp [ownerWr], le_rfl, le_rfl⟩
    · simp only [ite_true]
      exact ⟨(slotA (1 + edgeStart r), slotA (1 + ftsEdgeOff r + roundL r)),
        by simp [ownerWr], le_rfl, by unfold slotA; omega⟩
theorem tops_of_arr {t : MachineState} {r dst ow : Nat} {top : List Node}
    (harr : Arr t (ownerBase dst r ow) (if r = 0 then 16 else 2) fun j => top.getD j 0) :
    TopsAt t (ownerBase dst r ow) ((List.range (if r = 0 then 8 else 1)).map fun i => (top.getD (2 * i) 0, top.getD (2 * i + 1) 0)) := by
  intro j hj
  simp only [List.length_map, List.length_range] at hj
  have h1 : 2 * j < if r = 0 then 16 else 2 := by split_ifs at * <;> omega
  have h2 : 2 * j + 1 < if r = 0 then 16 else 2 := by split_ifs at * <;> omega
  have hg : (((List.range (if r = 0 then 8 else 1)).map fun i => (top.getD (2 * i) 0, top.getD (2 * i + 1) 0)).getD j 0) =
      (top.getD (2 * j) 0, top.getD (2 * j + 1) 0) := by
    simp [List.getD_eq_getElem?_getD, hj]
  rw [hg, nd_iff, nd_iff]
  have a1 := harr (2 * j) h1
  have a2 := harr (2 * j + 1) h2
  rw [show ownerBase dst r ow + 32 * (2 * j) = ownerBase dst r ow + 64 * j by omega] at a1
  rw [show ownerBase dst r ow + 32 * (2 * j + 1) = ownerBase dst r ow + 64 * j + 32 by omega] at a2
  exact ⟨a1, a2⟩
theorem cost_bounds (U ow r : Nat) :
    (r = 14 → 24 + 22 + (4 * (47 + 21 * CodeW.capAt U ow 14 2) + 40) + 2 + 4 + climbK U ow 14 2 + 14 ≤ ownK r ∧
      4 * CodeW.capAt U ow 14 2 + climbB U ow 14 2 ≤ ownB 14) ∧
    (r = 0 → 24 + 1 + 9 + (1 + 16 * 60 + 2) + 4 + climbK U ow 0 4 + 14 ≤ ownK r ∧
      16 + climbB U ow 0 4 ≤ ownB 0) ∧
    (r = 1 → 24 + 1 + 2 + 8 + 9 + climbK U ow 1 4 + 14 ≤ ownK r ∧
      climbB U ow 1 4 ≤ ownB 1) ∧
    (2 ≤ r → r < 14 → 24 + 1 + 2 + 5 + 9 + climbK U ow r 3 + 14 ≤ ownK r ∧
      climbB U ow r 3 ≤ ownB r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    simp [ownK, climbK, climbB, ownB, CodeW.capAt, CodeW.capsAt, CodeW.caps]
  · rintro rfl
    simp [ownK, climbK, climbB, ownB, CodeW.capAt, CodeW.capsAt, CodeW.caps]
  · rintro rfl
    simp only [ownK, climbK, climbB, ownB, CodeW.capAt, CodeW.capsAt, CodeW.caps,
      show (1 : Nat) ≠ 0 by decide, show (1 : Nat) < 14 by decide,
      show (3 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
      or_false, and_true, false_and, ite_true, ite_false]
    split_ifs <;> decide
  · intro h2 h14
    simp only [ownK, climbK, climbB, ownB, CodeW.capAt, CodeW.capsAt, CodeW.caps,
      show r ≠ 0 by omega, show r ≠ 1 by omega, h14,
      show (2 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 0 by decide,
      or_false, false_and, ite_true, ite_false]
    decide
theorem smGroup_mid_eq {r ow x : Nat} (hr : 2 ≤ r) (hr14 : r < 14) (hx : x < 8) :
    smGroup r ow x = (8 * ow) % 512 + x ∧ smGroup r ow x < 512 := by
  simp only [smGroup, child, roundL, show ¬ r < 2 by omega, hr14, show r ≠ 1 by omega, ite_true, ite_false]
  omega
theorem smGroup_r1_eq {ow x : Nat} (hx : x < 16) :
    smGroup 1 ow x = (16 * ow) % 512 + 512 * (ow / 256) + x := by
  simp only [smGroup, child, roundL, show (1 : Nat) < 2 by decide, ite_true]
  omega
theorem nodeHiBit_eq_zero {nd : Node} (h : nd.toNat < 2 ^ 128) : nodeHiBit nd = 0 := by
  unfold nodeHiBit
  have hfalse : nd[128] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; rfl
  simp [hfalse]
def r14CL (gd : Item) (seeds : List Node) (ow : Nat) : CL where
  U := gd.pos.U
  pos := gd.pos.nat
  r := 14
  ow := ow
  d := 2
  ds := ownerDigits gd 14 ow
  inp := 0x50000 + 64 * ow
  st := 16
  n := 4
  out := 0x5c400
  sib := if decide (ow = gd.owner 14) then gd.ch.leaf 14 else 2 ^ 64 - 1
  slot := slotA 0
  g := fun x => seeds.getD (4 * ow + x) 0
theorem r14_setup (h14 : CodeAt im 0x4348 ownerR14) (hS1 : CodeAt im 0x34b8 ownerHoleS1)
    (hS2 : CodeAt im 0x3734 ownerHoleS2) {gd : Item} {seeds : List Node} {ow dst : Nat}
    (how : ow < nOwners gd.pos.U 14)
    (hro : BookMem s) (hdigs : OwnerDigs s gd 14 ow) (hsd : SeedsAt s seeds)
    (hpc : s.pc = 0x4348#64) (h5 : s.getReg .x5 = 0x4000#64) (h8 : s.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow))
    (h11 : s.getReg .x11 = W ow) (h13 : s.getReg .x13 = (if decide (ow = gd.owner 14) then W (gd.ch.leaf 14) else -1))
    (h15 : s.getReg .x15 = W (Survive.roundCap gd.pos.U ow 14))
    (m0 : s.getMem 0x4500#64 = W 14) (m1 : s.getMem 0x4508#64 = W (Survive.roundCap gd.pos.U ow 14))
    (m2 : s.getMem 0x4510#64 = (if decide (ow = gd.owner 14) then W (gd.ch.leaf 14) else -1))
    (m3 : s.getMem 0x4518#64 = W (ownerBase dst 14 ow)) :
    ∃ t1, Steps im s 22 22 t1 ∧ t1.pc = 0x295c#64 ∧
      (r14CL gd seeds ow).Ok ∧ (r14CL gd seeds ow).Regs t1 0 ∧
      InAt t1 (r14CL gd seeds ow) ∧ Env t1 gd 14 ow dst 1 ∧
      Fr allClob [(0x4530, 0x4540)] s t1 := by
  have how512 : ow < 512 := lt_of_lt_of_le how (nOwners_cap gd.pos 14).1
  obtain ⟨hcap8, hcapB⟩ := roundCap_ok gd.pos.U ow 14 (by decide)
  have hcap2 : (extractByte (s.getMem (W (Survive.roundCap gd.pos.U ow 14))) 2).zeroExtend 64 = W (CodeW.capAt gd.pos.U ow 14 2) := by
    simpa [Survive.roundField] using roundCap_extractByte hro (U := gd.pos.U) (ow := ow) (r := 14) (j := 2) (by decide) (by decide)
  have hlen14 : 2 < (CodeW.capsAt gd.pos.U ow 14).length := by simp [CodeW.capsAt, CodeW.caps]
  have hdig2 : s.getMem 0x1250#64 = W ((ownerDigits gd 14 ow).getD 2 0) := by
    have hlt : 2 < (ownerDigits gd 14 ow).length := by rw [(owner_caps gd 14 ow (by decide)).1]; exact hlen14
    have := hdigs 2 hlt
    rwa [show ADDR_BGS_DIGS + W (8 * 2) = 0x1250#64 by decide] at this
  have hs0a : Steps im s 4 4 (bR14a.res.toState s) := blk14 bR14a h14 (by decide) rfl hpc (by
    ev [bR14a.res, h15, bv_ofNat_add]
    exact ⟨by omega, av1 (by omega)⟩)
  let t1a := bR14a.res.toState s
  have x5_1a : t1a.getReg .x5 = 0x4000#64 := h5
  have hs0b : Steps im t1a 15 15 (bR14b.res.toState t1a) := symRun_sound bR14b hS1 t1a rfl (by
    ev [bR14b.res, x5_1a]; decide)
  let t1b := bR14b.res.toState t1a
  have hs0c : Steps im t1b 3 3 (bR14c.res.toState t1b) := symRun_sound bR14c hS2 t1b rfl trivial
  let t1 := bR14c.res.toState t1b
  have hs0 : Steps im s 22 22 t1 := (hs0a.trans hs0b).trans hs0c
  have hm1 : MemEqOutside [(0x4530, 0x4540)] s t1 := by
    intro x hx
    have h1 := hx _ (List.mem_singleton.mpr rfl); dsimp only at h1
    have hne (a : Word) (ha : 0x4530 ≤ a.toNat ∧ a.toNat < 0x4540) : x ≠ a := by rintro rfl; omega
    change memEval t1a bR14b.res.st.mem x = s.getMem x
    rw [memEval_eq_of_ne]
    · rfl
    · intro kv hkv; simp only [bR14b.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x5_1a] <;> exact hne _ (by decide)
  have f1 : Fr allClob [(0x4530, 0x4540)] s t1 :=
    ⟨(SymState.regsPreserved (clob := allClob) rfl s _).trans
      ((SymState.regsPreserved (clob := allClob) rfl t1a _).trans
        (SymState.regsPreserved (clob := allClob) rfl t1b _) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h), hm1⟩
  have hlf_lt : gd.ch.leaf 14 < 4 := leaf_lt_pow gd (by decide)
  have hok14 : (r14CL gd seeds ow).Ok := by
    refine ⟨by dsimp only [r14CL]; decide, by dsimp only [r14CL]; decide, by dsimp only [r14CL]; decide,
      dig_le_cap gd (by decide) hlen14, capAt_le_17 _ _ _ _,
      by dsimp only [r14CL]; omega, by dsimp only [r14CL], by dsimp only [r14CL]; omega,
      by dsimp only [r14CL], by dsimp only [r14CL]; decide, by dsimp only [r14CL, slotA], by dsimp only [r14CL, slotA]; decide,
      by dsimp only [r14CL]; omega, by dsimp only [r14CL]; decide, by dsimp only [r14CL, slotA]; decide,
      Or.inl (by dsimp only [r14CL]; omega), Or.inr (by dsimp only [r14CL, slotA]; omega), Or.inr (by dsimp only [r14CL, slotA]; decide),
      by dsimp only [r14CL]; split_ifs <;> omega, bgsWord1_lt _ _ _⟩
  have hrg14 : (r14CL gd seeds ow).Regs t1 0 := by
    refine ⟨by ev [t1, t1b, t1a, bR14a.res, bR14b.res, bR14c.res, h8]; rfl, ?_,
      by ev [t1, t1b, t1a, bR14a.res, bR14b.res, bR14c.res]; dsimp only [r14CL],
      by ev [t1, t1b, t1a, bR14a.res, bR14b.res, bR14c.res],
      by ev [t1, t1b, t1a, bR14a.res, bR14b.res, bR14c.res]; dsimp only [r14CL],
      by ev [t1, t1b, t1a, bR14a.res, bR14b.res, bR14c.res]; dsimp only [r14CL],
      by ev [t1, t1b, t1a, bR14a.res, bR14b.res, bR14c.res]; simp [r14CL, CL.flag, flagOf],
      by ev [t1, t1b, t1a, bR14a.res, bR14b.res, bR14c.res]; dsimp only [r14CL, CL.hdr]; decide,
      ?_, by ev [t1, t1b, t1a, bR14a.res, bR14b.res, bR14c.res]; dsimp only [r14CL, slotA], ?_, ?_⟩
    · ev [t1, t1b, t1a, bR14a.res, bR14b.res, bR14c.res, h11, show (6#64).toNat % 64 = 6 from rfl, shl_nat, bv_ofNat_add]
      dsimp only [r14CL]; congr 1; omega
    · ev [t1, t1b, t1a, bR14a.res, bR14b.res, bR14c.res, h13]; simp only [Nat.zero_le, ite_true]; dsimp only [r14CL]; cases decide (ow = gd.owner 14) <;> rfl
    · ev [t1, t1b, t1a, bR14a.res, bR14b.res, bR14c.res, UnOp.eval, LoadKind.fromWord, h15]; exact hcap2
    · ev [t1, t1b, t1a, bR14a.res, bR14b.res, bR14c.res]; exact hdig2
  have hin14 : InAt t1 (r14CL gd seeds ow) := by
    intro j hj
    dsimp only [r14CL] at hj
    obtain ⟨⟨w0, w1⟩, hlt⟩ := hsd (4 * ow + j) (by omega)
    have hnd_lo0 : nodeLo0 (seeds.getD (4 * ow + j) 0) = W (seeds.getD (4 * ow + j) 0).toNat := by
      apply BitVec.eq_of_toNat_eq; simp [nodeLo0, BitVec.extractLsb'_toNat]
    have hnd_lo1 : nodeLo1 (seeds.getD (4 * ow + j) 0) = W ((seeds.getD (4 * ow + j) 0).toNat / 2 ^ 64) := by
      apply BitVec.eq_of_toNat_eq; simp [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hnd_hi : nodeHiBit (seeds.getD (4 * ow + j) 0) = 0 := nodeHiBit_eq_zero hlt
    have hidx : 0x50000 + 16 * (4 * ow + j) = 0x50000 + 64 * ow + 16 * j := by omega
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [r14CL]
      rw [mem_nat hm1 (by omega) (by simp; omega), ← hidx, w0, hnd_lo0]
    · dsimp only [r14CL]
      rw [mem_nat hm1 (by omega) (by simp; omega), ← hidx, ← bv_ofNat_add (0x50000 + 16 * (4 * ow + j)) 8, w1, hnd_lo1]
    · dsimp only [r14CL, CL.flag, flagOf, hiOf]
      change 0#64 = BitVec.ofNat 64 (nodeHiBit (seeds.getD (4 * ow + j) 0))
      rw [hnd_hi]
  have henv1 : Env t1 gd 14 ow dst 1 := by
    have hmem_at : ∀ a, t1.getMem a = memEval t1a bR14b.res.st.mem a := fun _ => rfl
    refine ⟨ro_frame hm1 (fun n hn => by unfold bookBase at hn; simp; omega) hro,
      fun j hj => by
        have hlen := ownerDigits_len_le4 gd 14 ow
        rw [← hdigs j hj, show ADDR_BGS_DIGS = W 0x1240 from rfl, bv_ofNat_add]
        exact mem_nat hm1 (by omega) (by simp; omega),
      (mem_nat hm1 (by decide) (by simp)).trans m0,
      (mem_nat hm1 (by decide) (by simp)).trans m1,
      (mem_nat hm1 (by decide) (by simp)).trans m2,
      (mem_nat hm1 (by decide) (by simp)).trans m3,
      by rw [hmem_at]; simp [bR14b.res, memEval, Addr.eval, E.eval, x5_1a],
      by rw [hmem_at]; simp [bR14b.res, memEval, Addr.eval, E.eval, x5_1a]; rfl⟩
  exact ⟨t1, hs0, rfl, hok14, hrg14, hin14, henv1, f1⟩
theorem r14_leaves (hW : CodeAt im 0x33a4 ownerHoleW) (h14 : CodeAt im 0x4348 ownerR14)
    (hS1 : CodeAt im 0x34b8 ownerHoleS1) (hS2 : CodeAt im 0x3734 ownerHoleS2)
    (hA2 : CodeAt im 0x295c ownerHoleA2) (hch : CodeAt im 0x2ea4 CODE_run_chain) {gd : Item} {seeds : List Node} {ow dst : Nat}
    (how : ow < nOwners gd.pos.U 14)
    (hro : BookMem s) (hdigs : OwnerDigs s gd 14 ow) (hsd : SeedsAt s seeds)
    (hpc : s.pc = 0x4348#64) (h5 : s.getReg .x5 = 0x4000#64) (h8 : s.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow))
    (h11 : s.getReg .x11 = W ow) (h13 : s.getReg .x13 = (if decide (ow = gd.owner 14) then W (gd.ch.leaf 14) else -1))
    (h15 : s.getReg .x15 = W (Survive.roundCap gd.pos.U ow 14))
    (m0 : s.getMem 0x4500#64 = W 14) (m1 : s.getMem 0x4508#64 = W (Survive.roundCap gd.pos.U ow 14))
    (m2 : s.getMem 0x4510#64 = (if decide (ow = gd.owner 14) then W (gd.ch.leaf 14) else -1))
    (m3 : s.getMem 0x4518#64 = W (ownerBase dst 14 ow)) :
    Run im s (seqM (fun x => ftsChainSaveM gd.pos.U gd.pos.nat 14 ow 2 x ((ownerDigits gd 14 ow).getD 2 0) (seeds.getD (4 * ow + x) 0)) 4 0)
      (22 + (4 * (47 + 21 * CodeW.capAt gd.pos.U ow 14 2) + 40) + 2 + 4) (4 * CodeW.capAt gd.pos.U ow 14 2) fun t lv =>
        lv.length = 4 ∧ t.pc = 0x3a6c#64 ∧ t.getReg .x5 = 0x4000#64 ∧ Env t gd 14 ow dst 1 ∧
        t.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow) ∧ t.getReg .x9 = W 0x5c400 ∧ t.getReg .x21 = W 32 ∧
        Arr t 0x5c400 4 (fun j => (lv.getD j 0).1) ∧
        (ow = gd.owner 14 → Nd t (slotA 0) (lv.getD (gd.ch.leaf 14) 0).2) ∧
        Fr allClob [hbR, (0x4530, 0x4540), (0x5c400, 0x5c480),
          if decide (ow = gd.owner 14) then (slotA 0, slotA 0 + 24) else (0, 0)] s t := by
  obtain ⟨t1, hs0, pt1, hok14, hrg14, hin14, henv1, f1⟩ :=
    r14_setup h14 hS1 hS2 how hro hdigs hsd hpc h5 h8 h11 h13 h15 m0 m1 m2 m3
  have hlf_lt : gd.ch.leaf 14 < 4 := leaf_lt_pow gd (by decide)
  have hcl := cl_loop hA2 hch hok14 (by dsimp only [r14CL]; decide) pt1 hrg14 hin14
  dsimp only [r14CL, CL.cap, CL.e] at hcl
  have hwr14 : Sub (r14CL gd seeds ow).wr [hbR, (0x4530, 0x4540), (0x5c400, 0x5c480),
      if decide (ow = gd.owner 14) then (slotA 0, slotA 0 + 24) else (0, 0)] := by
    intro x hx
    simp only [CL.wr, r14CL, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨hbR, by simp, le_rfl, le_rfl⟩
    · exact ⟨(0x5c400, 0x5c480), by simp, le_rfl, le_rfl⟩
    · by_cases hact : ow = gd.owner 14
      · have hs : (if decide (ow = gd.owner 14) then gd.ch.leaf 14 else 2 ^ 64 - 1) < 4 := by
          simp [decide_eq_true hact, hlf_lt]
        simp only [hs, ite_true]
        exact ⟨(slotA 0, slotA 0 + 24), by simp [decide_eq_true hact], le_rfl, le_rfl⟩
      · have hs : ¬ (if decide (ow = gd.owner 14) then gd.ch.leaf 14 else 2 ^ 64 - 1) < 4 := by
          simp [decide_eq_false hact]
        simp only [hs, ite_false]
        exact ⟨(0, 0), by simp [decide_eq_false hact], le_rfl, le_rfl⟩
  refine (Run.steps hs0 le_rfl (Run.andThen (c := 2 + 4) hcl fun t2 lv ⟨hl2, p2, rg2, f2, arr2, ed2⟩ => ?_)).mono
    (by omega) le_rfl fun _ _ h => h
  have hsDa : Steps im t2 2 2 (bD0a.res.toState t2) := blkA2 bD0a hA2 (by decide) rfl p2 trivial
  let t3 := bD0a.res.toState t2
  have hx22 : t2.getReg .x22 = 1#64 := rg2.x22.trans (by simp [r14CL, CL.flag, flagOf])
  have p3 : t3.pc = 0x3400#64 := by ev [t3, bD0a.res, hx22]; decide
  have x5_3 : t3.getReg .x5 = 0x4000#64 := rfl
  have hsC : Steps im t3 4 4 (bCLIMB.res.toState t3) := blkW bCLIMB hW (by decide) rfl p3 trivial
  let t4 := bCLIMB.res.toState t3
  have f34 : Fr allClob [] t2 t4 :=
    ((frR rfl rfl [] : Fr [.x5] [] t2 t3).weaken (by decide) (by simp [Sub])).trans
      ((frR rfl rfl [] : Fr [.x9, .x21] [] t3 t4).weaken (by decide) (by simp [Sub]))
  have hf1_sub : Sub [(0x4530, 0x4540)] [hbR, (0x4530, 0x4540), (0x5c400, 0x5c480),
      if decide (ow = gd.owner 14) then (slotA 0, slotA 0 + 24) else (0, 0)] := by
    intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨(0x4530, 0x4540), by simp, le_rfl, le_rfl⟩
  have fall : Fr allClob [hbR, (0x4530, 0x4540), (0x5c400, 0x5c480),
      if decide (ow = gd.owner 14) then (slotA 0, slotA 0 + 24) else (0, 0)] s t4 :=
    ((f1.weaken (fun _ h => h) hf1_sub).trans (f2.weaken (fun _ h => h) hwr14)).trans
      (f34.weaken (fun _ h => h) (by simp [Sub]))
  have hcl_far : ∀ n, (bookBase ≤ n ∨ (0x1240 ≤ n ∧ n < 0x1260) ∨ (0x4500 ≤ n ∧ n < 0x4540)) →
      ∀ x ∈ (r14CL gd seeds ow).wr, n < x.1 ∨ x.2 ≤ n := by
    intro n hn x hx; unfold bookBase at hn
    simp only [CL.wr, r14CL, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · dsimp [hbR]; omega
    · omega
    · split_ifs <;> (try unfold slotA) <;> omega
  have henv4 : Env t4 gd 14 ow dst 1 :=
    (henv1.frame f2.2 (fun n hn => hcl_far n (Or.inl hn))
      (fun n h1 h2 => hcl_far n (Or.inr (Or.inl ⟨h1, h2⟩)))
      (fun n h1 h2 => hcl_far n (Or.inr (Or.inr ⟨h1, h2⟩)))).frame f34.2 (by simp) (by simp) (by simp)
  refine ⟨t4, 2 + 4, by omega, hsDa.trans hsC, hl2, rfl, (SymState.regsPreserved (clob := [.x9, .x21]) rfl t3 _ .x5 (by decide)).trans x5_3, henv4, ?_, rfl, rfl,
    arr2.frame f34.2 (by decide) (by simp), fun hact => ?_, fall⟩
  · exact (SymState.regsPreserved (clob := [.x9, .x21]) rfl t3 _ .x8 (by decide)).trans
      ((SymState.regsPreserved (clob := [.x5]) rfl t2 _ .x8 (by decide)).trans rg2.x8)
  · have hnd := (ed2 (by dsimp [r14CL]; simp [decide_eq_true hact, hlf_lt])).frame f34.2 (by unfold slotA; decide) (by simp)
    simp only [decide_eq_true hact, ite_true] at hnd
    exact hnd
theorem owner_run_aux (hc : CodeAt im 0x4ac4 ownerCode) (hM2 : CodeAt im 0x4334 ownerMid2)
    (hW : CodeAt im 0x33a4 ownerHoleW) (hC : CodeAt im 0x3a6c ownerHoleC)
    (hS1 : CodeAt im 0x34b8 ownerHoleS1) (hS2 : CodeAt im 0x3734 ownerHoleS2) (hP : CodeAt im 0x4d8c ownerHoleP) (hR14 : CodeAt im 0x4348 ownerR14)
    (hA1 : CodeAt im 0x27b8 ownerHoleA1)
    (hA2 : CodeAt im 0x295c ownerHoleA2) (hoB2 : CodeAt im 0x4c90 ownerHoleB2)
    (hmg : CodeAt im 0x2460 CODE_hash_merge_m)
    (hnd : CodeAt im 0x3924 CODE_hout_node_c1) (hex : CodeAt im 0x4d1c ownerEx)
    (hch : CodeAt im 0x2ea4 CODE_run_chain) (hnl4 : CodeAt im 0x2d68 ownerNl4)
    {s : MachineState} {seed : List Node} {gd : Item} {r src dst ow : Nat}
    {tops : List (Node × Node)} {mg : List (List Node)}
    (henv : OwEnv s seed gd r src dst tops mg) (hr : r < 15) (how : ow < nOwners gd.pos.U r)
    (hbuf : buffers r src dst) (hpc : s.pc = 0x4ac4#64) (h1 : s.getReg .x1 = pc 71)
    (h10 : s.getReg .x10 = W r) (h11 : s.getReg .x11 = W ow) (h12 : s.getReg .x12 = W src)
    (h13 : s.getReg .x13 = (if decide (ow = gd.owner r) then W (gd.ch.leaf r) else -1))
    (h14 : s.getReg .x14 = W (ownerBase dst r ow)) (h15 : s.getReg .x15 = W (Survive.roundCap gd.pos.U ow r))
    (hdigs : OwnerDigs s gd r ow) :
    Run im s (buildOwner seed gd r tops mg ow) (ownK r) (ownB r) fun t o =>
      t.pc = pc 71 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside (owR (decide (ow = gd.owner r)) r (ownerBase dst r ow)
        (ownerBase dst r (ow + 1)) (s.getReg .x2).toNat) s t ∧
      OwnOut t gd r dst ow o ∧ OwnerDigs t gd r ow := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hsp : s.getReg .x2 = 0xfa0000#64 := henv.args.sp
  have hsrc : src = 0xa0000 ∨ src = 0xa8000 := hbuf.1
  have hoff := off_le r hr
  have hedEq := edgeCount_eq r
  obtain ⟨hob8, hobLo, hobStep, hobHi, hdstHi⟩ := ownerBase_bounds hr how hbuf
  obtain ⟨t0, sE0, p0, sp0, x5_0, x8_0, x10_0, x11_0, x12_0, x13_0, x14_0, x15_0,
    m0_r, m0_cap, m0_lf, m0_dst, sav0, f0⟩ :=
    entry_run hc hr how hpc hsp henv.dig.pos h10 h11 h12 h13 h14 h15
  have hro0 : BookMem t0 :=
    ro_frame f0.2 (fun n hn => by unfold bookBase at hn; simp; omega) henv.ro
  have hdig0 : OwnerDigs t0 gd r ow := fun j hj => by
    have hlen := ownerDigits_len_le4 gd r ow
    rw [← hdigs j hj, show ADDR_BGS_DIGS = W 0x1240 from rfl, bv_ofNat_add]
    exact mem_nat f0.2 (by omega) (by simp; omega)
  have hf0_sub : Sub [(0x4500, 0x4520), (0xf9ff98, 0xfa0000)] (ownerWr (decide (ow = gd.owner r)) r dst ow) := by
    intro x hx; simp at hx; rcases hx with rfl | rfl
    · exact ⟨(0x4500, 0x4540), by simp [ownerWr], le_rfl, by omega⟩
    · exact ⟨(0xf9ff98, 0xfa0000), by simp [ownerWr], le_rfl, le_rfl⟩
  have hfinish_climb : ∀ {u : MachineState} {lv : List (Node × Node)} {res : List Node × List Node},
      u.pc = 0x4d1c#64 →
      Fr allClob (ownerWr (decide (ow = gd.owner r)) r dst ow) s u →
      Saved s u →
      res.1.length = (if r = 0 then 16 else 2) →
      Arr u (ownerBase dst r ow) (if r = 0 then 16 else 2) (fun j => res.1.getD j 0) →
      res.2.length = edgeCount r (roundL r) →
      (ow = gd.owner r → ∀ j < edgeCount r (roundL r), Nd u (slotA (1 + edgeStart r + j)) (res.2.getD j 0)) →
      (ow = gd.owner r → r = 14 → Nd u (slotA 0) (lv.getD (gd.ch.leaf r) 0).2) →
      ∃ t, Steps im u 14 14 t ∧
        t.pc = pc 71 ∧ RegsPreserved callerClob s t ∧
        MemEqOutside (owR (decide (ow = gd.owner r)) r (ownerBase dst r ow)
          (ownerBase dst r (ow + 1)) (s.getReg .x2).toNat) s t ∧
        OwnOut t gd r dst ow ((List.range (if r = 0 then 8 else 1)).map fun i => (res.1.getD (2 * i) 0, res.1.getD (2 * i + 1) 0),
          (lv.getD (gd.ch.leaf r) 0).2, res.2) ∧
        OwnerDigs t gd r ow := by
    intro u lv res pu fu savu _ harru hel_len hedu hgu
    obtain ⟨t, sEX, pt, rt, mt⟩ := exit_run hex pu ((fu.1 .x2 (by decide)).trans hsp) h1 fu.1 savu
    have hmem_ow : MemEqOutside (ownerWr (decide (ow = gd.owner r)) r dst ow) s t :=
      fun a ha => (mt a).trans (fu.2 a ha)
    refine ⟨t, sEX, pt, rt, ?_, ?_, ?_⟩
    · rw [hsp]; exact mem_ownerWr_owR hmem_ow
    · refine ⟨by simp [ownerPairs], ?_, fun hact => ⟨fun hr14 => ?_, fun j hj => ?_⟩, hel_len⟩
      · have ht := tops_of_arr harru
        intro j hj; obtain ⟨a, b⟩ := ht j hj
        exact ⟨NodeAt.same mt a, NodeAt.same mt b⟩
      · rw [nd_iff]; exact (hgu hact hr14).frame (frame_of_eq mt) (by unfold slotA; decide) (by simp)
      · rw [nd_iff]; exact (hedu hact j hj).frame (frame_of_eq mt) (by unfold slotA; omega) (by simp)
    · intro j hj
      have hlen := ownerDigits_len_le4 gd r ow
      rw [← hdigs j hj, show ADDR_BGS_DIGS = W 0x1240 from rfl, bv_ofNat_add]
      exact mem_nat hmem_ow (by omega) (ownerWr_disj_digs hr how hbuf _ (by omega) (by omega))
  obtain ⟨hB14, hB0, hB1, hBm⟩ := cost_bounds gd.pos.U ow r
  unfold buildOwner ftsOwnerM
  by_cases hr14 : r = 14
  · subst hr14
    rw [if_pos rfl] at p0
    have hsd0 : SeedsAt t0 seed := fun j hj => by
      obtain ⟨⟨w0, w1⟩, hlt⟩ := henv.sd rfl j hj
      refine ⟨⟨(mem_nat f0.2 (by omega) (by simp; omega)).trans w0, ?_⟩, hlt⟩
      rw [bv_ofNat_add]; exact (mem_nat f0.2 (by omega) (by simp; omega)).trans (by rwa [bv_ofNat_add] at w1)
    have hlv := r14_leaves hW hR14 hS1 hS2 hA2 hch how hro0 hdig0 hsd0 p0 x5_0 x8_0 x11_0 x13_0 x15_0 m0_r m0_cap m0_lf m0_dst
    simp only [ftsLeavesM, ite_true]
    obtain ⟨hK, hB⟩ := hB14 rfl
    refine (Run.steps sE0 le_rfl (Run.bind hlv (K' := climbK gd.pos.U ow 14 2 + 14) (B' := climbB gd.pos.U ow 14 2)
      fun t1 lv ⟨hl1, p1, x5_1, env1, x8_1, x9_1, x21_1, arr1, gu1, f1⟩ => ?_)).mono (by omega) (by omega) fun _ _ h => h
    have hin1 : ∀ j < 2 ^ 2, Nd t1 (0x5c400 + 32 * j) ((lv.map Prod.fst).getD j 0) := fun j hj => by
      have hj' : j < lv.length := by omega
      have hget : (lv.map Prod.fst).getD j 0 = (lv.getD j 0).1 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      rw [hget]; exact arr1 j hj
    have hcl := climb_run hW hC hA1 hA2 hmg hnd hch hnl4 (by decide : 14 < 15) how hbuf 2 (lv.map Prod.fst) t1 0x5c400 32
      (by decide) (by decide) (fun h => by omega) p1 x5_1 env1 x8_1 x9_1 x21_1
      (by decide) (by decide) le_rfl (by decide) (fun _ => Or.inl (by omega)) hin1
    refine (Run.bind hcl (K' := 14) (B' := 0) fun t2 res ⟨p2, f2, hl2, arr2, el2, ed2⟩ => ?_).mono
      le_rfl (by omega) fun _ _ h => h
    have hf1_sub : Sub [hbR, (0x4530, 0x4540), (0x5c400, 0x5c480),
        if decide (ow = gd.owner 14) then (slotA 0, slotA 0 + 24) else (0, 0)]
        (ownerWr (decide (ow = gd.owner 14)) 14 dst ow) := by
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨hbR, by simp [ownerWr], le_rfl, le_rfl⟩
      · exact ⟨(0x4500, 0x4540), by simp [ownerWr], by omega, le_rfl⟩
      · exact ⟨(0x5c200, 0x5c600), by simp [ownerWr], by omega, by omega⟩
      · split_ifs with ha
        · exact ⟨(slotA 0, slotA 0 + 24), by simp [ownerWr, ha], le_rfl, le_rfl⟩
        · exact ⟨(0, 0), by simp [ownerWr, ha], le_rfl, le_rfl⟩
    have fall : Fr allClob (ownerWr (decide (ow = gd.owner 14)) 14 dst ow) s t2 :=
      ((f0.weaken (fun _ h => h) hf0_sub).trans (f1.weaken (fun _ h => h) hf1_sub)).trans
        (f2.weaken (fun _ h => h) (climbWr_sub_ownerWr _ 14 dst ow))
    have sav2 : Saved s t2 :=
      (sav0.frame f1.2 (fun n h1 h2 x hx => by
        simp [hbR] at hx; rcases hx with rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · split_ifs <;> (try unfold slotA) <;> omega)).frame f2.2
        (ownerWr_disj_saved (by decide) how hbuf)
    have hgu2 : ow = gd.owner 14 → 14 = 14 → Nd t2 (slotA 0) (lv.getD (gd.ch.leaf 14) 0).2 := fun hact _ =>
      (gu1 hact).frame f2.2 (by unfold slotA; decide) (by
        intro x hx; simp only [climbWr, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · dsimp [hbR]; unfold slotA; omega
        · unfold slotA; omega
        · unfold slotA; omega
        · unfold slotA; omega
        · split_ifs <;> (try unfold slotA edgeStart ftsEdgeOff) <;> omega)
    obtain ⟨t3, sEX, hres⟩ := hfinish_climb p2 fall sav2 hl2 arr2 el2 ed2 hgu2
    exact Run.steps sEX le_rfl (Run.ret hres)
  · rw [if_neg hr14] at p0
    have hsE1 : Steps im t0 1 1 (bE1.res.toState t0) := blk bE1 hc (by decide) p0 trivial
    let t1 := bE1.res.toState t0
    have fE1 : Fr [] [] t0 t1 := frR rfl rfl _
    have x5_1 : t1.getReg .x5 = 0x4000#64 := (fE1.1 .x5 (by simp)).trans x5_0
    have x8_1 : t1.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow) := (fE1.1 .x8 (by simp)).trans x8_0
    have x10_1 : t1.getReg .x10 = W r := (fE1.1 .x10 (by simp)).trans x10_0
    have x11_1 : t1.getReg .x11 = W ow := (fE1.1 .x11 (by simp)).trans x11_0
    have x12_1 : t1.getReg .x12 = W src := (fE1.1 .x12 (by simp)).trans x12_0
    have p1 : t1.pc = if r = 0 then 0x4d8c#64 else pcO 25 := by
      ev [t1, bE1.res, x10_0]
      by_cases h : r = 0
      · subst h; decide
      · rw [if_neg h, if_neg (by rw [beq_iff_eq, ofNat_inj (by omega) (by decide)]; exact h)]; rfl
    by_cases hr0 : r = 0
    · subst hr0
      rw [if_pos rfl] at p1
      have hsR0 : Steps im t1 9 9 (bR0.res.toState t1) := blkP bR0 hP (by decide) rfl p1 (by
        ev [bR0.res, x5_1]; decide)
      let t2 := bR0.res.toState t1
      have hm2 : MemEqOutside [(0x4530, 0x4540)] t1 t2 := by
        intro x hx; have h1 := hx _ (List.mem_singleton.mpr rfl); dsimp only at h1
        have hne (a : Word) (ha : 0x4530 ≤ a.toNat ∧ a.toNat < 0x4540) : x ≠ a := by rintro rfl; omega
        rw [show t2.getMem x = memEval t1 bR0.res.st.mem x from rfl, memEval_eq_of_ne]
        intro kv hkv; simp only [bR0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x5_1] <;> exact hne _ (by decide)
      have f2 : Fr allClob [(0x4530, 0x4540)] t1 t2 := ⟨SymState.regsPreserved rfl t1 _, hm2⟩
      have hmem2 : ∀ a, t2.getMem a = memEval t1 bR0.res.st.mem a := fun _ => rfl
      have henv2 : Env t2 gd 0 ow dst 3 :=
        ⟨ro_frame hm2 (fun n hn => by unfold bookBase at hn; simp; omega) ⟨hro0.edge,hro0.mid⟩,
         fun j hj => by
           have hlen := ownerDigits_len_le4 gd 0 ow
           rw [← hdig0 j hj, show ADDR_BGS_DIGS = W 0x1240 from rfl, bv_ofNat_add]
           exact mem_nat hm2 (by omega) (by simp; omega),
         (mem_nat hm2 (by decide) (by simp)).trans m0_r,
         (mem_nat hm2 (by decide) (by simp)).trans m0_cap,
         (mem_nat hm2 (by decide) (by simp)).trans m0_lf,
         (mem_nat hm2 (by decide) (by simp)).trans m0_dst,
         by rw [hmem2]; simp [bR0.res, memEval, Addr.eval, E.eval, x5_1],
         by rw [hmem2]; simp [bR0.res, memEval, Addr.eval, E.eval, x5_1]; rfl⟩
      obtain ⟨htlen, htops⟩ := henv.tp.resolve_left (by decide)
      have hm02 : MemEqOutside [(0x4500, 0x4540), (0xf9ff98, 0xfa0000)] s t2 := by
        have h0a : MemEqOutside [(0x4500, 0x4540), (0xf9ff98, 0xfa0000)] s t0 :=
          MemEqOutside.sub f0.2 fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact ⟨(0x4500, 0x4540), by simp, le_rfl, by omega⟩
            · exact ⟨(0xf9ff98, 0xfa0000), by simp, le_rfl, le_rfl⟩
        have h0b : MemEqOutside [(0x4500, 0x4540), (0xf9ff98, 0xfa0000)] t0 t1 :=
          MemEqOutside.sub fE1.2 (by simp [Sub])
        have h0c : MemEqOutside [(0x4500, 0x4540), (0xf9ff98, 0xfa0000)] t1 t2 :=
          MemEqOutside.sub hm2 fun x hx => by
            rw [List.mem_singleton.1 hx]
            exact ⟨(0x4500, 0x4540), by simp, by omega, le_rfl⟩
        exact (h0a.trans h0b).trans h0c
      have htops2 : TopsAt t2 src tops := tops_frame hm02
        (by omega) (by rw [htlen]; exact (nOwners_cap gd.pos 1).1)
        (fun n h1 h2 x hx => by simp at hx; rcases hx with rfl | rfl <;> omega) htops
      have hml := ml_loop hW hoB2 hmg hnd (pos := gd.pos.nat) hU how hsrc htlen htops2 rfl
        (by ev [t2, bR0.res, x8_1]) (by ev [t2, bR0.res, x12_1]) rfl rfl
        (by ev [t2, bR0.res, x11_1, show (4#64).toNat % 64 = 4 from rfl, shl_nat]; congr 1; omega)
      simp only [ftsLeavesM, show (0 : Nat) ≠ 14 by decide, show ¬ 1 ≤ (0 : Nat) by decide, ite_false]
      obtain ⟨hK, hB⟩ := hB0 rfl
      refine (Run.steps ((sE0.trans hsE1).trans hsR0) le_rfl (Run.bind hml (K' := 4 + climbK gd.pos.U ow 0 4 + 14)
        (B' := climbB gd.pos.U ow 0 4) fun t3 lv ⟨hl3, p3, x5_3, x8_3, arr3, f3⟩ => ?_)).mono
        (by omega) (by omega) fun _ _ h => h
      have hsC : Steps im t3 4 4 (bCLIMB.res.toState t3) := blkW bCLIMB hW (by decide) rfl p3 trivial
      let t4 := bCLIMB.res.toState t3
      have f4 : Fr [.x9, .x21] [] t3 t4 := frR rfl rfl _
      have henv4 : Env t4 gd 0 ow dst 3 :=
        (henv2.frame f3.2 (fun n hn => by unfold bookBase at hn; simp [hbR]; omega)
          (fun n h1 h2 => by simp [hbR]; omega) (fun n h1 h2 => by simp [hbR]; omega)).frame
          f4.2 (by simp) (by simp) (by simp)
      have hin4 : ∀ j < 2 ^ 4, Nd t4 (0x5c400 + 32 * j) ((lv.map Prod.fst).getD j 0) := fun j hj => by
        have hj' : j < lv.length := by omega
        have hget : (lv.map Prod.fst).getD j 0 = (lv.getD j 0).1 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
        rw [hget]; exact (arr3 j hj).frame f4.2 (by omega) (by simp)
      have hcl := climb_run hW hC hA1 hA2 hmg hnd hch hnl4 (by decide : 0 < 15) how hbuf 4 (lv.map Prod.fst) t4 0x5c400 32
        (by decide) (by decide) (fun _ => rfl) rfl ((f4.1 .x5 (by decide)).trans x5_3) henv4 ((f4.1 .x8 (by decide)).trans x8_3) rfl rfl
        (by decide) (by decide) le_rfl (by decide) (fun _ => Or.inl (by omega)) hin4
      refine (Run.steps hsC le_rfl (Run.bind hcl (K' := 14) (B' := 0) fun t5 res ⟨p5, f5, hl5, arr5, el5, ed5⟩ => ?_)).mono
        (by omega) (by omega) fun _ _ h => h
      have hf2_sub : Sub [(0x4530, 0x4540)] (ownerWr (decide (ow = gd.owner 0)) 0 dst ow) := by
        intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨(0x4500, 0x4540), by simp [ownerWr], by omega, le_rfl⟩
      have hf3_sub : Sub [hbR, (0x5c400, 0x5c600)] (ownerWr (decide (ow = gd.owner 0)) 0 dst ow) := by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact ⟨hbR, by simp [ownerWr], le_rfl, le_rfl⟩
        · exact ⟨(0x5c200, 0x5c600), by simp [ownerWr], by omega, le_rfl⟩
      have fall : Fr allClob (ownerWr (decide (ow = gd.owner 0)) 0 dst ow) s t5 :=
        ((((f0.weaken (fun _ h => h) hf0_sub).trans (fE1.weaken (by decide) (by simp [Sub]))).trans
          (f2.weaken (fun _ h => h) hf2_sub)).trans
          ((f3.weaken (fun _ h => h) hf3_sub).trans (f4.weaken (by decide) (by simp [Sub])))).trans
          (f5.weaken (fun _ h => h) (climbWr_sub_ownerWr _ 0 dst ow))
      have sav5 : Saved s t5 :=
        ((((sav0.frame fE1.2 (by simp)).frame hm2 (fun n h1 h2 => by simp; omega)).frame
          f3.2 (fun n h1 h2 => by simp [hbR]; omega)).frame f4.2 (by simp)).frame
          f5.2 (ownerWr_disj_saved (by decide) how hbuf)
      obtain ⟨t6, sEX, hres⟩ := hfinish_climb p5 fall sav5 hl5 arr5 el5 ed5 (fun _ h => absurd h (by decide))
      exact Run.steps sEX le_rfl (Run.ret hres)
    · rw [if_neg hr0] at p1
      have hsE2 : Steps im t1 2 2 (bE2.res.toState t1) := blk bE2 hc (by decide) p1 trivial
      let t2 := bE2.res.toState t1
      have fE2 : Fr [.x6] [] t1 t2 := frR rfl rfl _
      have x5_2 : t2.getReg .x5 = 0x4000#64 := (fE2.1 .x5 (by decide)).trans x5_1
      have x8_2 : t2.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow) := (fE2.1 .x8 (by decide)).trans x8_1
      have x11_2 : t2.getReg .x11 = W ow := (fE2.1 .x11 (by decide)).trans x11_1
      have p2 : t2.pc = if r = 1 then pcO 27 else 0x4334#64 := by
        ev [t2, bE2.res, x10_1]
        by_cases h : r = 1
        · subst h; decide
        · rw [if_neg h, if_pos (by rw [bne_iff_ne, ne_eq, ofNat_inj (by omega) (by decide)]; exact h)]
      have hr1_le : 1 ≤ r := by omega
      simp only [ftsLeavesM, hr14, hr1_le, ite_true, ite_false, pure_bind]
      by_cases hr1 : r = 1
      · subst hr1
        rw [if_pos rfl] at p2
        have hsE3 : Steps im t2 8 8 (bE3.res.toState t2) := blk bE3 hc (by decide) p2 trivial
        let t3 := bE3.res.toState t2
        have fE3 : Fr [.x6, .x7, .x28] [] t2 t3 := frR rfl rfl _
        have x5_3 : t3.getReg .x5 = 0x4000#64 := (fE3.1 .x5 (by decide)).trans x5_2
        have x8_3 : t3.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow) := (fE3.1 .x8 (by decide)).trans x8_2
        have x6_3 : t3.getReg .x6 = 3#64 := rfl
        have hsMC : Steps im t3 9 9 (bMIDC.res.toState t3) := blk bMIDC hc (by decide) rfl (by
          ev [bMIDC.res, x5_3]; decide)
        let t4 := bMIDC.res.toState t3
        have hm4 : MemEqOutside [(0x4530, 0x4540)] t3 t4 := by
          intro x hx; have h1 := hx _ (List.mem_singleton.mpr rfl); dsimp only at h1
          have hne (a : Word) (ha : 0x4530 ≤ a.toNat ∧ a.toNat < 0x4540) : x ≠ a := by rintro rfl; omega
          rw [show t4.getMem x = memEval t3 bMIDC.res.st.mem x from rfl, memEval_eq_of_ne]
          intro kv hkv; simp only [bMIDC.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x5_3] <;> exact hne _ (by decide)
        have f4 : Fr allClob [(0x4530, 0x4540)] t3 t4 := ⟨SymState.regsPreserved rfl t3 _, hm4⟩
        have hmem4 : ∀ a, t4.getMem a = memEval t3 bMIDC.res.st.mem a := fun _ => rfl
        have how512 : ow < 512 := lt_of_lt_of_le how (nOwners_cap gd.pos 1).1
        have hgrp : t3.getReg .x7 = W (smGroup 1 ow 0) := by
          ev [t3, bE3.res, x11_2, show (4#64).toNat % 64 = 4 from rfl, show (8#64).toNat % 64 = 8 from rfl,
            show (9#64).toNat % 64 = 9 from rfl, shl_nat, bv_and_511, shr_nat 8 (show ow < 2 ^ 64 by omega), bv_ofNat_add]
          have := smGroup_r1_eq (ow := ow) (x := 0) (by decide)
          rw [this]; congr 1; omega
        have hln : t3.getReg .x28 = W (smLaneAt 1 ow) := by
          ev [t3, bE3.res, x11_2, show (5#64).toNat % 64 = 5 from rfl, shr_nat 5 (show ow < 2 ^ 64 by omega), bv_and_7]
          unfold smLaneAt CodeW.lane1; simp only [ite_true]
        let inp1 := 0xb0000 + 256 * smGroup 1 ow 0 + 32 * smLaneAt 1 ow
        have hx9_4 : t4.getReg .x9 = W inp1 := by
          ev [t4, bMIDC.res, hgrp, hln, show (8#64).toNat % 64 = 8 from rfl, show (5#64).toNat % 64 = 5 from rfl,
            shl_nat, bv_ofNat_add]
          dsimp [inp1]; congr 1; omega
        have henv4 : Env t4 gd 1 ow dst 3 :=
          ⟨ro_frame hm4 (fun n hn => by unfold bookBase at hn; simp; omega) ⟨hro0.edge,hro0.mid⟩,
           fun j hj => by
             have hlen := ownerDigits_len_le4 gd 1 ow
             rw [← hdig0 j hj, show ADDR_BGS_DIGS = W 0x1240 from rfl, bv_ofNat_add]
             exact mem_nat hm4 (by omega) (by simp; omega),
           (mem_nat hm4 (by decide) (by simp)).trans m0_r,
           (mem_nat hm4 (by decide) (by simp)).trans m0_cap,
           (mem_nat hm4 (by decide) (by simp)).trans m0_lf,
           (mem_nat hm4 (by decide) (by simp)).trans m0_dst,
           by rw [hmem4]; simp [bMIDC.res, memEval, Addr.eval, E.eval, x5_3, x6_3],
           by rw [hmem4]; simp [bMIDC.res, memEval, Addr.eval, E.eval, x5_3, x6_3]; rfl⟩
        have hrl1_15 := round1_lookup hU how (by decide : 15 < 16)
        have hin4 : ∀ j < 2 ^ 4, Nd t4 (inp1 + 256 * j)
            ((((List.range (2 ^ roundL 1)).map fun x => ((mg.getD (smGroup 1 ow x) []).getD (smLaneAt 1 ow) 0, (0 : Node))).map Prod.fst).getD j 0) := by
          intro j hj
          have hrl_j := round1_lookup hU how hj
          have hrow := henv.row (by decide) (by decide) (smGroup 1 ow j) (by rw [henv.len]; exact hrl_j.1) (smLaneAt 1 ow) hrl_j.2.2.2.1
          rw [nd_iff] at hrow
          have haddr_j : inp1 + 256 * j = 0xb0000 + 256 * smGroup 1 ow j + 32 * smLaneAt 1 ow := by
            have := smGroup_r1_eq (ow := ow) (x := j) hj
            have h0 := smGroup_r1_eq (ow := ow) (x := 0) (by decide)
            dsimp [inp1]; omega
          rw [haddr_j]
          have hj' : j < 16 := by omega
          have hget : ((((List.range (2 ^ roundL 1)).map fun x => ((mg.getD (smGroup 1 ow x) []).getD (smLaneAt 1 ow) 0, (0 : Node))).map Prod.fst).getD j 0) =
              (mg.getD (smGroup 1 ow j) []).getD (smLaneAt 1 ow) 0 := by
            simp [List.getD_eq_getElem?_getD, roundL, List.getElem?_range hj']
          rw [hget]
          exact (hrow.frame f0.2 (by omega) (by simp; omega)).frame hm4 (by omega) (by simp; omega)
        have hsm15 : smGroup 1 ow 0 + 15 = smGroup 1 ow 15 := by
          have := smGroup_r1_eq (ow := ow) (x := 15) (by decide)
          have h0 := smGroup_r1_eq (ow := ow) (x := 0) (by decide); omega
        have hcl := climb_run hW hC hA1 hA2 hmg hnd hch hnl4 (by decide : 1 < 15) how hbuf 4 _ t4 inp1 256
          (by decide) (by decide) (fun h => by omega) rfl (by ev [t4, bMIDC.res, x5_3]) henv4
          (by ev [t4, bMIDC.res, x8_3]) hx9_4 rfl
          (by dsimp [inp1]; omega) (by decide) (by dsimp [inp1]; omega)
          (by dsimp [inp1]; omega) (fun h => by omega) hin4
        obtain ⟨hK, hB⟩ := hB1 rfl
        refine (Run.steps (((sE0.trans hsE1).trans hsE2).trans (hsE3.trans hsMC)) le_rfl
          (Run.bind hcl (K' := 14) (B' := 0) fun t5 res ⟨p5, f5, hl5, arr5, el5, ed5⟩ => ?_)).mono
          (by omega) (by omega) fun _ _ h => h
        have hf4_sub : Sub [(0x4530, 0x4540)] (ownerWr (decide (ow = gd.owner 1)) 1 dst ow) := by
          intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨(0x4500, 0x4540), by simp [ownerWr], by omega, le_rfl⟩
        have fall : Fr allClob (ownerWr (decide (ow = gd.owner 1)) 1 dst ow) s t5 :=
          (((((f0.weaken (fun _ h => h) hf0_sub).trans (fE1.weaken (by decide) (by simp [Sub]))).trans
            (fE2.weaken (by decide) (by simp [Sub]))).trans
            ((fE3.weaken (by decide) (by simp [Sub])).trans (f4.weaken (fun _ h => h) hf4_sub)))).trans
            (f5.weaken (fun _ h => h) (climbWr_sub_ownerWr _ 1 dst ow))
        have sav5 : Saved s t5 :=
          (sav0.frame hm4 (fun n h1 h2 => by simp; omega)).frame f5.2 (ownerWr_disj_saved (by decide) how hbuf)
        obtain ⟨t6, sEX, hres⟩ := hfinish_climb p5 fall sav5 hl5 arr5 el5 ed5 (fun _ h => absurd h (by decide))
        exact Run.steps sEX le_rfl (Run.ret hres)
      · rw [if_neg hr1] at p2
        have hr2 : 2 ≤ r := by omega
        have hr14' : r < 14 := by omega
        have hsM2a : Steps im t2 5 5 (bMID2a.res.toState t2) := symRun_sound bMID2a hM2 t2 p2 trivial
        let t3 := bMID2a.res.toState t2
        have fM2a : Fr [.x6, .x7, .x28] [] t2 t3 := frR rfl rfl _
        have x5_3 : t3.getReg .x5 = 0x4000#64 := (fM2a.1 .x5 (by decide)).trans x5_2
        have x8_3 : t3.getReg .x8 = W (bgsWord1 gd.pos.nat 0 ow) := (fM2a.1 .x8 (by decide)).trans x8_2
        have x6_3 : t3.getReg .x6 = 2#64 := rfl
        have hsMC : Steps im t3 9 9 (bMIDC.res.toState t3) := blk bMIDC hc (by decide) rfl (by
          ev [bMIDC.res, x5_3]; decide)
        let t4 := bMIDC.res.toState t3
        have hm4 : MemEqOutside [(0x4530, 0x4540)] t3 t4 := by
          intro x hx; have h1 := hx _ (List.mem_singleton.mpr rfl); dsimp only at h1
          have hne (a : Word) (ha : 0x4530 ≤ a.toNat ∧ a.toNat < 0x4540) : x ≠ a := by rintro rfl; omega
          rw [show t4.getMem x = memEval t3 bMIDC.res.st.mem x from rfl, memEval_eq_of_ne]
          intro kv hkv; simp only [bMIDC.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x5_3] <;> exact hne _ (by decide)
        have f4 : Fr allClob [(0x4530, 0x4540)] t3 t4 := ⟨SymState.regsPreserved rfl t3 _, hm4⟩
        have hmem4 : ∀ a, t4.getMem a = memEval t3 bMIDC.res.st.mem a := fun _ => rfl
        have how512 : ow < 512 := lt_of_lt_of_le how (by
          have := (nOwners_cap gd.pos r).1; unfold nCap at this; rwa [if_neg (by omega)] at this)
        have hgrp : t3.getReg .x7 = W (smGroup r ow 0) := by
          ev [t3, bMID2a.res, x11_2, show (3#64).toNat % 64 = 3 from rfl, shl_nat, bv_and_511]
          have h0 := (smGroup_mid_eq hr2 hr14' (ow := ow) (x := 0) (by decide)).1
          rw [h0]; congr 1; omega
        have hln : t3.getReg .x28 = W (smLaneAt r ow) := by
          ev [t3, bMID2a.res, x11_2, show (6#64).toNat % 64 = 6 from rfl, shr_nat 6 (show ow < 2 ^ 64 by omega)]
          unfold smLaneAt smLane; rw [if_neg hr1]
        let inpM := 0xb0000 + 256 * smGroup r ow 0 + 32 * smLaneAt r ow
        have hx9_4 : t4.getReg .x9 = W inpM := by
          ev [t4, bMIDC.res, hgrp, hln, show (8#64).toNat % 64 = 8 from rfl, show (5#64).toNat % 64 = 5 from rfl,
            shl_nat, bv_ofNat_add]
          dsimp [inpM]; congr 1; omega
        have henv4 : Env t4 gd r ow dst 2 :=
          ⟨ro_frame hm4 (fun n hn => by unfold bookBase at hn; simp; omega) ⟨hro0.edge,hro0.mid⟩,
           fun j hj => by
             have hlen := ownerDigits_len_le4 gd r ow
             rw [← hdig0 j hj, show ADDR_BGS_DIGS = W 0x1240 from rfl, bv_ofNat_add]
             exact mem_nat hm4 (by omega) (by simp; omega),
           (mem_nat hm4 (by decide) (by simp)).trans m0_r,
           (mem_nat hm4 (by decide) (by simp)).trans m0_cap,
           (mem_nat hm4 (by decide) (by simp)).trans m0_lf,
           (mem_nat hm4 (by decide) (by simp)).trans m0_dst,
           by rw [hmem4]; simp [bMIDC.res, memEval, Addr.eval, E.eval, x5_3, x6_3],
           by rw [hmem4]; simp [bMIDC.res, memEval, Addr.eval, E.eval, x5_3, x6_3, roundL, show ¬ r ≤ 1 by omega, hr14']⟩
        have hln8 : smLaneAt r ow < 8 := by unfold smLaneAt smLane; rw [if_neg hr1]; omega
        have hmg_len : mg.length = 512 := by rw [henv.len]; unfold smGroups; rw [if_neg hr1, if_pos ⟨hr2, hr14'⟩]
        have hin4 : ∀ j < 2 ^ 3, Nd t4 (inpM + 256 * j)
            ((((List.range (2 ^ roundL r)).map fun x => ((mg.getD (smGroup r ow x) []).getD (smLaneAt r ow) 0, (0 : Node))).map Prod.fst).getD j 0) := by
          intro j hj
          obtain ⟨hge, hglt⟩ := smGroup_mid_eq hr2 hr14' (ow := ow) hj
          have h0 := (smGroup_mid_eq hr2 hr14' (ow := ow) (x := 0) (by decide)).1
          have hrow := henv.row hr1_le hr14' (smGroup r ow j) (by rw [hmg_len]; exact hglt) (smLaneAt r ow) hln8
          rw [nd_iff] at hrow
          have haddr_j : inpM + 256 * j = 0xb0000 + 256 * smGroup r ow j + 32 * smLaneAt r ow := by
            dsimp [inpM]; omega
          rw [haddr_j]
          have hj' : j < 8 := by omega
          have hget : ((((List.range (2 ^ roundL r)).map fun x => ((mg.getD (smGroup r ow x) []).getD (smLaneAt r ow) 0, (0 : Node))).map Prod.fst).getD j 0) =
              (mg.getD (smGroup r ow j) []).getD (smLaneAt r ow) 0 := by
            simp [List.getD_eq_getElem?_getD, roundL, show ¬ r ≤ 1 by omega, hr14', List.getElem?_range hj']
          rw [hget]
          exact (hrow.frame f0.2 (by omega) (by simp; omega)).frame hm4 (by omega) (by simp; omega)
        have hsm7 := (smGroup_mid_eq hr2 hr14' (ow := ow) (x := 7) (by decide))
        have hsm0 := (smGroup_mid_eq hr2 hr14' (ow := ow) (x := 0) (by decide)).1
        have hrl3 : roundL r = 3 := by unfold roundL; rw [if_neg (by omega), if_pos hr14']
        have hcl := climb_run hW hC hA1 hA2 hmg hnd hch hnl4 hr how hbuf 3 _ t4 inpM 256
          (by decide) (by omega) (fun h => by omega) rfl (by ev [t4, bMIDC.res, x5_3]) henv4
          (by ev [t4, bMIDC.res, x8_3]) hx9_4 rfl
          (by dsimp [inpM]; omega) (by decide) (by dsimp [inpM]; omega)
          (by dsimp [inpM]; omega) (fun h => by omega) hin4
        rw [← hrl3] at hcl
        obtain ⟨hK, hB⟩ := hBm hr2 hr14'
        rw [← hrl3] at hK hB
        refine (Run.steps (((sE0.trans hsE1).trans hsE2).trans (hsM2a.trans hsMC)) le_rfl
          (Run.bind hcl (K' := 14) (B' := 0) fun t5 res ⟨p5, f5, hl5, arr5, el5, ed5⟩ => ?_)).mono
          (by omega) (by omega) fun _ _ h => h
        have hf4_sub : Sub [(0x4530, 0x4540)] (ownerWr (decide (ow = gd.owner r)) r dst ow) := by
          intro x hx; rw [List.mem_singleton.1 hx]; exact ⟨(0x4500, 0x4540), by simp [ownerWr], by omega, le_rfl⟩
        have fall : Fr allClob (ownerWr (decide (ow = gd.owner r)) r dst ow) s t5 :=
          (((((f0.weaken (fun _ h => h) hf0_sub).trans (fE1.weaken (by decide) (by simp [Sub]))).trans
            (fE2.weaken (by decide) (by simp [Sub]))).trans
            ((fM2a.weaken (by decide) (by simp [Sub])).trans (f4.weaken (fun _ h => h) hf4_sub)))).trans
            (f5.weaken (fun _ h => h) (climbWr_sub_ownerWr _ r dst ow))
        have sav5 : Saved s t5 :=
          (sav0.frame hm4 (fun n h1 h2 => by simp; omega)).frame f5.2 (ownerWr_disj_saved hr how hbuf)
        obtain ⟨t6, sEX, hres⟩ := hfinish_climb p5 fall sav5 hl5 arr5 el5 ed5 (fun _ h => absurd h hr14)
        exact Run.steps sEX le_rfl (Run.ret hres)
end RvsOwn
theorem owner_run {im : Image} (h : CodeAt im 0x4ac4 ownerCode)
    (hM2 : CodeAt im 0x4334 ownerMid2)
    (hW : CodeAt im 0x33a4 ownerHoleW)
    (hC : CodeAt im 0x3a6c ownerHoleC)
    (hS1 : CodeAt im 0x34b8 ownerHoleS1)
    (hS2 : CodeAt im 0x3734 ownerHoleS2)
    (hP : CodeAt im 0x4d8c ownerHoleP) (hR14 : CodeAt im 0x4348 ownerR14)
    (hA1 : CodeAt im 0x27b8 ownerHoleA1)
    (hA2 : CodeAt im 0x295c ownerHoleA2)
    (hB2 : CodeAt im 0x4c90 ownerHoleB2)
    (hmg : CodeAt im 0x2460 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hash_merge_m)
    (hnd : CodeAt im 0x3924 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hout_node_c1)
    (hex : CodeAt im 0x4d1c ownerEx)
    (hch : CodeAt im 0x2ea4 CODE_run_chain)
    (hnl4 : CodeAt im 0x2d68 ownerNl4) : OwnerRun im := by
  intro s seed gd r src dst i tops mg henv hr hi hbuf hpc h1 h10 h11 h12 h13 h14 h15 hdigs
  refine (RvsOwn.owner_run_aux h hM2 hW hC hS1 hS2 hP hR14 hA1 hA2 hB2 hmg hnd hex hch hnl4 henv hr hi hbuf hpc h1 h10 h11 h12 h13 h14 h15 hdigs).conseq le_rfl ?_
  rintro t o c ⟨⟨p, rg, mm, out, digs⟩, hc1, hc2⟩ _
  exact ⟨p, rg, mm, out, digs, hc1, hc2⟩
end ShrincsGolfCandidate.S2769.Machine.Mid.Sign
