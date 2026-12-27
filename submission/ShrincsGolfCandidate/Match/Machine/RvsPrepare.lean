-- Modified 2026-12-21 (Yukon, OD: ownerCode's copy of `CODE_hash_merge_m` (owner words 267..286, 0x5df0) is dropped; its three callers (prepare word 404 and the owner's two merge calls) use the identical copy the guard blocks hold at 0x2460, and `CODE_hout_node_c1` slides from 0x5e40 to 0x5df0; signer 21,648 -> 21,568 B; ours)
-- Modified 2026-12-21 (Yukon, S4a: the four layer drivers share one NTT front and one scatter routine (132 -> 81 words); the image's last 38 words (twins tail, walk enter/return block, twins words 0..20) move into the freed words at 0x3888, the twins check's three far branches through jumps at 0x3920; signer 21996 -> 21844 bytes; ours): twins words at prepare words 329 and 335 jump back to twins word 5 at 0x38e0.
-- Modified 2026-12-21 (Yukon, MA: the prepare's three syndrome mul-add-reduce copies become one 59-word body (prepare words 250..291, 404..421) called from three sites (196..219); the twins check's words 20.. move into the freed words at 0x57f8 (prepare words 308..368); idea: Yukon signer R&D idea 3, extends P-r3; ported onto prasincs' submission 4c6cac16): `body_run` and the site lemmas replace the copies; syndrome budgets +25 (231, 725, 775).
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, R-w2+: image-end block moved into code holes as jal hops): prepare words 307..308 (0x5abc) hold twins word 80 and `j 0x2914`.
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): prepare words 250 and 293..308 re-encoded for the new `Lz.bR1`/`Lz.bR2`.
-- Modified 2026-12-19 (Yukon, R-f2: the decoder tail and the books generator's end check move into the twins free words at 0x2624 (plan: unit K5; hole: unit W)): prepare word 299 (`j bEnd`) re-encoded for 0x266c.
-- Modified 2026-12-19 (Yukon, R-h2: the books generator in prepare's free words; idea: Yukon K5, holes: unit P1): prepare words 221..250 and 293..308 hold `Lz.bR1` and `Lz.bR2`.
-- Modified 2026-12-18 (Yukon, P-r3: the prepare's two copies of the 31-word syndrome tail share one subroutine; idea: unit K5's dedup survey): `jal x5` at words 220 and 278 call it; it returns with `jalr x0,120(x5)`; +3 cycles per syndrome (masked and group budgets +6).
-- Modified 2026-12-19 (Yukon, R-h1: prepareCode's hash-merge copy jumps to ownerCode's; idea: Yukon K5): word 404 jumps to ownerCode's `CODE_hash_merge_m` at 0x60f4 (`bLHop`); words 405..423 are free; `Pa` carries the merge; lane budgets +1 (694, 729).
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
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
set_option linter.unusedSimpArgs false

/-- Yukon R-h2 (idea: Yukon K5): words 221..250 and 293..308 (dead after the prepare subroutine) hold the books
generator's pieces `Lz.bR1` and `Lz.bR2`. Yukon MA: words 196..219 are the three syndrome call sites, the shared
mul-add-reduce body is words 250..291 and 404..421, and words 308..368 hold the twins check's words 20.. (`twinsMoved`). -/
def prepareCode : List (BitVec 32) := [
  0x140b0663#32, 0xff2b0293#32, 0x14029463#32, 0x000012b7#32, 0x0e02b503#32, 0x00001337#32, 0x00a33423#32, 0x01003383#32,
  0x00733823#32, 0x01803383#32, 0x00733c23#32, 0x02033023#32, 0x02033423#32, 0x02033823#32, 0x02033c23#32, 0x00030513#32,
  0x00000293#32, 0x04000593#32, 0x00040637#32, 0x7e060693#32, 0x0000e737#32, 0x10170713#32, 0x000107b7#32, 0x00e53023#32,
  0x00000073#32, 0x00f70733#32, 0x02060613#32, 0xfed618e3#32, 0x00040537#32, 0x00050593#32, 0x00053703#32, 0x00853783#32,
  0xf6173813#32, 0xfff7b893#32, 0x01186833#32, 0x00481813#32, 0x00e5b023#32, 0x00f5b423#32, 0x010585b3#32, 0x01050513#32,
  0xfcd51ce3#32, 0x00d58a63#32, 0x0005b023#32, 0x0005b423#32, 0x01058593#32, 0xfed59ae3#32, 0x000405b7#32, 0x7d058593#32,
  0x00050637#32, 0x000586b7#32, 0x00040537#32, 0x00053703#32, 0x00853783#32, 0x00e63023#32, 0x00f63423#32, 0x01060613#32,
  0x06d60663#32, 0x00053703#32, 0x00853783#32, 0x01053803#32, 0x01853883#32, 0x010702b3#32, 0x00e2b333#32, 0x011783b3#32,
  0x00f3be33#32, 0x00638eb3#32, 0x007ebf33#32, 0x01ee6e33#32, 0xf612b313#32, 0xfffeb393#32, 0x00736333#32, 0x00134313#32,
  0x006e6e33#32, 0x41c00333#32, 0x09f37313#32, 0x006283b3#32, 0x0053be33#32, 0x01ce8eb3#32, 0x00753023#32, 0x01d53423#32,
  0x01050513#32, 0xfab510e3#32, 0xf81ff06f#32, 0xe29ff06f#32, 0xffff42b7#32, 0xf1728293#32, 0xffeb0313#32, 0x00337313#32,
  0x00331313#32, 0x0062d2b3#32, 0x0ff2f213#32, 0x000013b7#32, 0x1183b383#32, 0xffc38393#32, 0x02038063#32, 0xfffb0293#32,
  0x00029663#32, 0x07f00213#32, 0x0100006f#32, 0xffeb0293#32, 0x00029463#32, 0x0d700213#32, 0xfffb0293#32, 0x0012b293#32,
  0x005a91b3#32, 0x000b0fb7#32, 0xfffb0293#32, 0x00028c63#32, 0x007a7313#32, 0x003a5393#32, 0x00100f13#32, 0x036f1f13#32,
  0x0240006f#32, 0x00fa7313#32, 0x1ffa7393#32, 0x0043d393#32, 0x009a5293#32, 0x00829293#32, 0x005383b3#32, 0x00100f13#32,
  0x035f1f13#32, 0x00cb1e13#32, 0x400e0e13#32, 0x01031313#32, 0x006e6e33#32, 0x03039393#32, 0x000012b7#32, 0x0e02be83#32,
  0x007eeeb3#32, 0x1ffa7293#32, 0x0062d313#32, 0x00333313#32, 0x00231313#32, 0x0032d393#32, 0x0073f393#32, 0x0033b393#32,
  0x00139393#32, 0x00730333#32, 0x0072f393#32, 0x0033b393#32, 0x00730333#32, 0x00625333#32, 0x00137313#32, 0x38030463#32,
  0x001f1293#32, 0x01e282b3#32, 0x005e8eb3#32, 0x060f8f93#32, 0x3ac000ef#32, 0x000012b7#32, 0x0402b503#32, 0x0482b583#32,
  0x0502b603#32, 0x0582b683#32, 0x08700393#32, 0x0296d713#32, 0x027757b3#32, 0x02777733#32, 0x03871713#32, 0x01769813#32,
  0x00885813#32, 0x01076733#32, 0x03165813#32, 0x01076733#32, 0x02775833#32, 0x02777733#32, 0x03871713#32, 0x00f61893#32,
  0x0088d893#32, 0x01176733#32, 0x0395d893#32, 0x01176733#32, 0x027758b3#32, 0x02777733#32, 0x00759593#32, 0x0075d593#32,
  0x03971313#32, 0x0065e5b3#32, 0x00775713#32, 0x00afb023#32, 0x00bfb423#32, 0x00efb823#32, 0x03881313#32, 0x0068e8b3#32,
  0x00885813#32, 0x03079793#32, 0x00f86833#32, 0x0ffff293#32, 0x00040337#32, 0x006282b3#32, 0x0112b023#32, 0x0102b423#32,
  0x01ee8eb3#32, 0x020f8f93#32, 0x0ffff293#32, 0xf40292e3#32, 0x000402b7#32, 0x0602b503#32, 0x08700313#32, 0x00700393#32,
  0x08000593#32, 0xf60f8813#32, 0xf00f8893#32, 0x0bc000ef#32, 0x0682b503#32, 0x00004337#32, 0x73130313#32, 0x00e00393#32,
  0x0a000593#32, 0xf60f8813#32, 0xf20f8893#32, 0x09c000ef#32, 0x0c02b503#32, 0x08700313#32, 0x00700393#32, 0x0e000593#32,
  0xfc0f8813#32, 0xf40f8893#32, 0x080000ef#32, 0x2800006f#32, 0x00040937#32, 0x000609b7#32, 0x0589bc23#32, 0x0799bc23#32,
  0x00200413#32, 0x00641493#32, 0x012484b3#32, 0x00541a13#32, 0x013a0a33#32, 0x0184ec83#32, 0x0084ea83#32, 0x0284bb03#32,
  0x00300293#32, 0x0e5b6663#32, 0x000a8693#32, 0x00eda537#32, 0x00ef25b7#32, 0x00000893#32, 0xb95fd0ef#32, 0x00089c63#32,
  0x868fc06f#32, 0x00033023#32, 0x00830313#32, 0xfe731ce3#32, 0x5c40006f#32, 0xe1cff06f#32, 0xff813083#32, 0xff013403#32,
  0xfe813483#32, 0xdc1fc06f#32, 0x026506b3#32, 0x02653533#32, 0x40700333#32, 0x0076d733#32, 0x006696b3#32, 0x007557b3#32,
  0x00651533#32, 0x00a76733#32, 0x00bf8633#32, 0x00b285b3#32, 0x0005b503#32, 0x0085b583#32, 0x02c00f6f#32, 0xf0063503#32,
  0xf0863583#32, 0xf1063603#32, 0x01800f6f#32, 0x00083503#32, 0x00883583#32, 0x01083603#32, 0x00800f6f#32, 0x1f00006f#32,
  0x00c787b3#32, 0x00a686b3#32, 0x00a6b333#32, 0x00b70733#32, 0x00b733b3#32, 0x00670733#32, 0x00673333#32, 0x007787b3#32,
  0x006787b3#32, 0x000f0067#32, 0x00d00f93#32, 0x00adb023#32, 0x00bdb423#32, 0x020db823#32, 0x020dbc23#32, 0x07cdb023#32,
  0x07ddb423#32, 0x07edb823#32, 0x07fdbc23#32, 0xe51fd06f#32, 0x001c9513#32, 0x01950533#32, 0x00351513#32, 0x01550533#32,
  0x000a8593#32, 0x00a40637#32, 0x00a41293#32, 0x00560633#32, 0x04a5f663#32, 0x0005b283#32, 0x0085b303#32, 0x01863383#32,
  0x01858693#32, 0x02060713#32, 0x02a6f463#32, 0x0006b783#32, 0x00579a63#32, 0x0086b783#32, 0x00679663#32, 0x01873783#32,
  0xee778ae3#32, 0x01868693#32, 0x02070713#32, 0xfddff06f#32, 0x01858593#32, 0x02060613#32, 0xfb9ff06f#32, 0x018a3303#32,
  0xfff30313#32, 0x00131e13#32, 0x006e0e33#32, 0x003e1e13#32, 0x015e0e33#32, 0x010e6783#32, 0x0107d813#32, 0x03079793#32,
  0x0307d793#32, 0x000a0513#32, 0x00a403b7#32, 0x00a41e93#32, 0x01d383b3#32, 0x00531e93#32, 0x01d383b3#32, 0x00010eb7#32,
  0x01d50eb3#32, 0x000e3603#32, 0x008e3683#32, 0x0003b283#32, 0x0083bf03#32, 0x0103bf83#32, 0x0183b383#32, 0x005eb023#32,
  0x01eeb423#32, 0x01feb823#32, 0x00c53023#32, 0x00d53423#32, 0x00753823#32, 0x006a3c23#32, 0x04080263#32, 0xeedfb06f#32,
  0x0117de93#32, 0x1ffefe93#32, 0x4dd2b023#32, 0x0102be83#32, 0x1ffefe93#32, 0x4dd2b423#32, 0xcadfe06f#32, 0x0ff00393#32,
  0x01a7d313#32, 0x00001e37#32, 0x491e0e13#32, 0x03c35333#32, 0x02737333#32, 0x10683023#32, 0x98dfc06f#32, 0xec5fb06f#32,
  0x00000013#32, 0x038000ef#32, 0x08700693#32, 0x805fc0ef#32, 0x00afb023#32, 0x00bfb423#32, 0x00cfb823#32, 0x01ee8eb3#32,
  0x020f8f93#32, 0x0ffff293#32, 0xfc029ee3#32, 0x001a0a13#32, 0xba3a6ce3#32, 0x00000a13#32, 0xb55ff06f#32, 0x1ffa7293#32,
  0x00629293#32, 0x005402b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32, 0x0302b883#32,
  0x000e0513#32, 0x000e8593#32, 0x825fc06f#32, 0x03975313#32, 0x00779793#32, 0x0067e7b3#32, 0x08700393#32, 0x0277f7b3#32,
  0x00771713#32, 0x00775713#32, 0x03979313#32, 0x00676733#32, 0x0077d793#32, 0x00d8b023#32, 0x00e8b423#32, 0x00f8b823#32,
  0x00008067#32, 0x01000eb7#32, 0xa70e8e93#32, 0x0001a337#32, 0x03833e03#32, 0x00001337#32, 0x0e033603#32, 0x00965593#32,
  0x0e833503#32, 0x00c51513#32, 0x00450513#32, 0x00114f37#32, 0xd1ff0f13#32, 0x00005db7#32, 0x900d8d93#32, 0xdcdff06f#32]

theorem prepare_length : prepareCode.length = 424 := rfl
theorem prepare_fits : prepareCode.length ≤ 424 := prepare_length.le

namespace RvsPrep

variable {im : Image}

/-- Yukon R-h: the prepare block and the guard blocks' `CODE_hash_merge_m` (Yukon OD: at 0x2460; word 404 jumps there). -/
abbrev Pa (im : Image) := CodeAt im 0x5614 prepareCode ∧ CodeAt im 0x2460 CODE_hash_merge_m ∧ CodeAt im 0x23e4 CODE_hout_node_c1
abbrev pcP (i : Nat) : Word := 0x5614 + BitVec.ofNat 64 (4 * i)
abbrev cutP (i n : Nat) := (prepareCode.drop i).take n

theorem Pa.sub (h : Pa im) (i n : Nat) (hn : i + n ≤ 424 := by decide) : CodeAt im (pcP i) (cutP i n) :=
  CodeAt.sub h.1 i n (by rw [prepare_length]; exact hn)

macro "pblock " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun {} (cutP $i $k) (pcP $i) $k)

theorem pblk {cfg : Config} {i k f : Nat} {r : Result} (hr : symRun cfg (cutP i k) (pcP i) f = some r)
    (hc : Pa im) (hk : i + k ≤ 424 := by decide) {s : MachineState} (hpc : s.pc = pcP i) (ho : r.obligs s) :
    Steps im s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (hc.sub i k hk) s hpc ho


def PRun (im : Image) (s : MachineState) {α : Type} (p : OracleComp HashSpec α) (K B : Nat)
    (P : MachineState → α → Prop) : Prop :=
  SimRun im s p K (fun t a c => P t a ∧ Cost c K B)

section Runs
variable {α β : Type} {s t : MachineState} {K K' B B' : Nat}

theorem PRun.mono {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} (h : PRun im s p K B P)
    (hK : K ≤ K') (hB : B ≤ B') (hP : ∀ t a, P t a → Q t a) : PRun im s p K' B' Q :=
  SimRun.conseq h hK fun t a c hc _ => ⟨hP t a hc.1, by simp only [Cost] at *; omega, by simp only [Cost] at *; omega⟩

theorem PRun.ret {a : α} {P : MachineState → α → Prop} (h : P s a) : PRun im s (pure a) 0 0 P :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl fun t b c hc _ => by
    obtain ⟨rfl, rfl, rfl⟩ := hc; exact ⟨h, by simp only [Cost]; omega, le_rfl⟩

theorem PRun.steps {p : OracleComp HashSpec α} {P : MachineState → α → Prop} {k c : Nat}
    (hs : Steps im s k c t) (hk : k ≤ c) (h : PRun im t p K B P) : PRun im s p (c + K) B P :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c' hc _ => by
    obtain ⟨c1, ⟨h1, h2, h3⟩, _, rfl⟩ := hc
    exact ⟨h1, by simp only [ExecCost.add, Nat.zero_add]; omega, by simp only [ExecCost.add, Nat.zero_add]; omega⟩

theorem PRun.bind {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {P : MachineState → α → Prop}
    {Q : MachineState → β → Prop} (h : PRun im s p K B P) (h' : ∀ t a, P t a → PRun im t (f a) K' B' Q) :
    PRun im s (p >>= f) (K + K') (B + B') Q :=
  (SimRun.bind h (P₂ := fun _ _ _ t a c => Q t a ∧ Cost c K' B')
    fun t a _ hc _ => h' t a hc.1).conseq le_rfl fun u b c hc _ => by
    obtain ⟨_, _, c1, c2, ⟨_, h2, h3⟩, _, ⟨h4, h5, h6⟩, _, rfl⟩ := hc
    exact ⟨h4, by simp only [ExecCost.add, Nat.mul_add]; omega, by simp only [ExecCost.add]; omega⟩

theorem PRun.andThen {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} {c : Nat}
    (h : PRun im s p K B P) (h' : ∀ t a, P t a → ∃ u k, k ≤ c ∧ Steps im t k c u ∧ Q u a) :
    PRun im s p (K + c) B Q := by
  have h2 : PRun im s (p >>= pure) (K + c) (B + 0) Q := PRun.bind h fun t a ha => by
    obtain ⟨u, k, hk, hs, hq⟩ := h' t a ha
    simpa using PRun.steps hs hk (PRun.ret (im := im) hq)
  rwa [bind_pure] at h2

theorem PRun.map {p : OracleComp HashSpec α} {P : MachineState → α → Prop} (f : α → β)
    (h : PRun im s p K B P) : PRun im s (f <$> p) K B (fun t b => ∃ a, P t a ∧ b = f a) :=
  (SimRun.map f h).conseq le_rfl fun _ _ _ ⟨a, ⟨h1, h2⟩, h3⟩ _ => ⟨⟨a, h1, h3⟩, h2⟩

theorem PRun.seqFrom {f : Nat → OracleComp HashSpec α} {n i0 : Nat} (Inv : Nat → List α → MachineState → Prop)
    (h : ∀ i as u, i0 ≤ i → i < i0 + n → as.length = i - i0 → Inv i as u →
      PRun im u (f i) K B fun t a => Inv (i + 1) (as ++ [a]) t) (h0 : Inv i0 [] s) :
    PRun im s (seqM f n i0) (n * K) (n * B) fun t as => as.length = n ∧ Inv (i0 + n) as t := by
  have key : ∀ m i as u, i + m = i0 + n → i0 ≤ i → as.length = i - i0 → Inv i as u →
      PRun im u (seqM f m i) (m * K) (m * B) fun t bs => (as ++ bs).length = n ∧ Inv (i0 + n) (as ++ bs) t := by
    intro m
    induction m with
    | zero =>
      intro i as u hi hi0 hl hI
      obtain rfl : i = i0 + n := by omega
      simp only [Nat.zero_mul]
      exact PRun.ret (by simp only [List.append_nil]; exact ⟨by omega, hI⟩)
    | succ m ih =>
      intro i as u hi hi0 hl hI
      have h1 := PRun.bind (h i as u hi0 (by omega) hl hI) (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs))
        (K' := m * K) (B' := m * B)
        (Q := fun t bs => (as ++ bs).length = n ∧ Inv (i0 + n) (as ++ bs) t) fun t a ha => by
          have h2 := PRun.bind (ih (i + 1) (as ++ [a]) t (by omega) (by omega) (by simp [hl]; omega) ha)
            (f := fun bs => pure (a :: bs)) (K' := 0) (B' := 0)
            (Q := fun t bs => (as ++ bs).length = n ∧ Inv (i0 + n) (as ++ bs) t) fun t bs hb =>
              PRun.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      exact h1.mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) fun _ _ h => h
  simpa using key n i0 [] s (by omega) le_rfl (by simp) h0

end Runs


section Tools
variable {s t u : MachineState}

def prepClob : List Reg := .x3 :: .x4 :: .x20 :: callerClob

theorem args_of_prepClob {gd : Item} {r src dst : Nat}
    (a : Args s gd r src dst) (h : RegsPreserved prepClob s t) : Args t gd r src dst := by
  constructor
  all_goals intros; rw [h _ (by decide)]
  exacts [a.sp, a.h8, a.h9, a.h18, a.h19, a.h21, a.h22, a.h23, a.h24, a.h25, a.h26, a.h27]

def PFr (cl : List Reg) (rs : List (Nat × Nat)) (s t : MachineState) : Prop := RegsPreserved cl s t ∧ MemEqOutside rs s t

theorem PFr.refl (cl : List Reg) (rs : List (Nat × Nat)) (s : MachineState) : PFr cl rs s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def PSub (rs rs' : List (Nat × Nat)) : Prop := ∀ r ∈ rs, ∃ r' ∈ rs', r'.1 ≤ r.1 ∧ r.2 ≤ r'.2

theorem PFr.weaken {cl cl' : List Reg} {rs rs' : List (Nat × Nat)} (h : PFr cl rs s t) (hc : ∀ r ∈ cl, r ∈ cl')
    (hr : PSub rs rs') : PFr cl' rs' s t :=
  ⟨h.1.mono hc, h.2.mono fun a ha r hr' => by obtain ⟨r', h1, h2, h3⟩ := hr r hr'; have := ha r' h1; omega⟩

theorem PFr.trans {cl : List Reg} {rs : List (Nat × Nat)} (h : PFr cl rs s t) (h' : PFr cl rs t u) : PFr cl rs s u :=
  ⟨h.1.trans h'.1 (fun _ h => h) fun _ h => h, h.2.trans h'.2⟩

theorem pfrR {r : Result} {cl : List Reg} (h : regFilePreserved cl r.st.regs = true) (hm : r.st.mem = [])
    (rs : List (Nat × Nat)) : PFr cl rs s (r.toState s) :=
  ⟨SymState.regsPreserved h s _, fun a _ => SymState.memEq_of_nil hm s _ a⟩

theorem pshl (a k : Nat) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem pshr {a : Nat} (k : Nat) (h : a < 2 ^ 64) : BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  have : a / 2 ^ k ≤ a := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt h, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]

theorem pinj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this,
    fun h => by rw [h]⟩

theorem pne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = !decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h ((pinj ha hb).1 e)
    simp [this, h]

theorem pult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem pav {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)

theorem pand {a : Nat} (k : Nat) (ha : a < 2 ^ 64) (hk : k < 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (a % 2 ^ k) := by
  have h := bv_and_mask_eq (BitVec.ofNat 64 a) k hk
  rw [bv_ofNat_toNat_of_lt ha] at h
  exact h

theorem pand1 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a &&& 1#64 = BitVec.ofNat 64 (a % 2) := pand 1 ha (by decide)
theorem pand3 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a &&& 7#64 = BitVec.ofNat 64 (a % 8) := pand 3 ha (by decide)
theorem pand4 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a &&& 15#64 = BitVec.ofNat 64 (a % 16) := pand 4 ha (by decide)
theorem pand8 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a &&& 255#64 = BitVec.ofNat 64 (a % 256) := pand 8 ha (by decide)
theorem pand9 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a &&& 511#64 = BitVec.ofNat 64 (a % 512) := pand 9 ha (by decide)

theorem psub_imm {a k : Nat} (hk : k ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (a - k) := by
  rw [bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show a + (2 ^ 64 - k) = (a - k) + 2 ^ 64 by omega, Nat.add_mod_right]

theorem synNeg {g : Nat} (hg : g < 1024) (n : Nat) (hn : 2 ^ 64 - 256 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 (0xb0000 + 256 * (g + 1)) + BitVec.ofNat 64 n =
      BitVec.ofNat 64 (0xb0000 + 256 * g + (n - (2 ^ 64 - 256))) := by
  have h : n = 2 ^ 64 - (2 ^ 64 - n) := by omega
  rw [h, psub_imm (by omega) (by omega)]
  apply congrArg (BitVec.ofNat 64); omega

theorem pmem {rs : List (Nat × Nat)} (h : MemEqOutside rs s t) {a : Nat} (ha : a < 2 ^ 64)
    (hr : ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) : t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
  h _ (by rwa [bv_ofNat_toNat_of_lt ha])

def PNd (s : MachineState) (a : Nat) (nd : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = nodeLo0 nd ∧ s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 nd ∧
    s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 (nodeHiBit nd)

theorem pnd_iff {a : Nat} {nd : Node} : NodeAt s (BitVec.ofNat 64 a) nd ↔ PNd s a nd := by
  simp only [NodeAt, PNd, bv_ofNat_add]

theorem PNd.frame {rs : List (Nat × Nat)} {a : Nat} {nd : Node} (h : PNd s a nd) (hm : MemEqOutside rs s t)
    (ha : a + 24 ≤ 2 ^ 64) (hr : ∀ r ∈ rs, a + 24 ≤ r.1 ∨ r.2 ≤ a) : PNd t a nd :=
  ⟨(pmem hm (by omega) fun r h => by have := hr r h; omega).trans h.1,
    (pmem hm (by omega) fun r h => by have := hr r h; omega).trans h.2.1,
    (pmem hm (by omega) fun r h => by have := hr r h; omega).trans h.2.2⟩

theorem store3 {k0 k1 k2 : Addr} {v0 v1 v2 : E} {a : Nat} {nd : Node}
    (ht : ∀ x, t.getMem x = memEval s [(k2, v2), (k1, v1), (k0, v0)] x)
    (ha : a + 24 ≤ 2 ^ 64) (h0 : k0.eval s = BitVec.ofNat 64 a) (h1 : k1.eval s = BitVec.ofNat 64 (a + 8))
    (h2 : k2.eval s = BitVec.ofNat 64 (a + 16))
    (e0 : v0.eval s = nodeLo0 nd) (e1 : v1.eval s = nodeLo1 nd) (e2 : v2.eval s = BitVec.ofNat 64 (nodeHiBit nd)) :
    PNd t a nd ∧ MemEqOutside [(a, a + 24)] s t := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · rw [ht]; simp only [memEval, h0, h1, h2, e0]
    rw [if_neg (by rw [pinj (by omega) (by omega)]; omega),
      if_neg (by rw [pinj (by omega) (by omega)]; omega), if_true]
  · rw [ht]; simp only [memEval, h0, h1, h2, e1]
    rw [if_neg (by rw [pinj (by omega) (by omega)]; omega), if_true]
  · rw [ht]; simp only [memEval, h0, h1, h2, e2, if_true]
  · have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 24 → x ≠ BitVec.ofNat 64 (a + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    rw [ht]; simp only [memEval, h0, h1, h2]
    rw [if_neg (hn 16 (by omega)), if_neg (hn 8 (by omega)), if_neg (by simpa using hn 0 (by omega))]

theorem htPos_lt (p : HTPos) : p.nat < 2 ^ 40 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 992 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 412 := p.lf3.isLt
  unfold HTPos.nat; omega

open Lean.Parser.Tactic in
macro "pev " "[" xs:simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval,
    E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, $xs,*])

end Tools


section Seeds

abbrev Pair := Word × Word
def valP (p : Pair) : Nat := p.1.toNat + 2 ^ 64 * p.2.toNat
theorem valP_lt (p : Pair) : valP p < 2 ^ 128 := by have := p.1.isLt; have := p.2.isLt; unfold valP; omega
def keepP (p : Pair) : Bool := decide (valP p < P_D)

def ltBit (x y : Word) : Word := if x.ult y then 1#64 else 0#64
def carryL (x y : Word) : Word := if (x + y).ult x then 1#64 else 0#64
def flagP (lo hi : Word) : Word := ltBit lo 0xffffffffffffff61#64 ||| ltBit hi 0xffffffffffffffff#64

theorem flagP_eq (lo hi : Word) : flagP lo hi = if keepP (lo, hi) then 1#64 else 0#64 := by
  have h1 := lo.isLt; have h2 := hi.isLt
  have hiff : (lo.toNat < 18446744073709551457 ∨ hi.toNat < 18446744073709551615) ↔ valP (lo, hi) < P_D := by
    simp only [valP, P_D]; omega
  simp only [flagP, ltBit, keepP, BitVec.ult, BitVec.reduceToNat, decide_eq_true_eq]
  by_cases a : lo.toNat < 18446744073709551457 <;> by_cases b : hi.toNat < 18446744073709551615
  · simp [a, b, hiff.1 (Or.inl a)]
  · simp [a, b, hiff.1 (Or.inl a)]
  · simp [a, b, hiff.1 (Or.inr b)]
  · have hno : ¬ valP (lo, hi) < P_D := fun h => by rcases hiff.2 h with h | h <;> contradiction
    simp [a, b, hno]

theorem carryL_val (x y : Word) : (x + y).toNat + 2 ^ 64 * (carryL x y).toNat = x.toNat + y.toNat := by
  have := x.isLt; have := y.isLt
  simp only [carryL, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  split <;> simp only [BitVec.reduceToNat] <;> omega

def rawAddP (p q : Pair) : Pair :=
  let lo := p.1 + q.1
  let c0 := carryL p.1 q.1
  let u := p.2 + q.2
  let c1 := carryL p.2 q.2
  let hi := u + c0
  let c2 := carryL u c0
  let ov := c1 ||| c2
  let t3 := ov ||| (flagP lo hi ^^^ 1#64)
  let w := (0#64 - t3) &&& 159#64
  (lo + w, hi + carryL lo w)

theorem rawAddP_val {p q : Pair} (hp : valP p < P_D) (hq : valP q < P_D) :
    valP (rawAddP p q) = (valP p + valP q) % P_D := by
  have h0 := carryL_val p.1 q.1
  have h1 := carryL_val p.2 q.2
  have h2 := carryL_val (p.2 + q.2) (carryL p.1 q.1)
  have hc0 : carryL p.1 q.1 = 0#64 ∨ carryL p.1 q.1 = 1#64 := by unfold carryL; split <;> simp
  have hc1 : carryL p.2 q.2 = 0#64 ∨ carryL p.2 q.2 = 1#64 := by unfold carryL; split <;> simp
  have hc2 : carryL (p.2 + q.2) (carryL p.1 q.1) = 0#64 ∨ carryL (p.2 + q.2) (carryL p.1 q.1) = 1#64 := by
    unfold carryL; split <;> simp
  have hlo := (p.1 + q.1).isLt; have hu := (p.2 + q.2).isLt; have hhi := (p.2 + q.2 + carryL p.1 q.1).isLt
  have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hq1 := q.1.isLt; have hq2 := q.2.isLt
  have hsum : (p.1 + q.1).toNat + 2 ^ 64 * (p.2 + q.2 + carryL p.1 q.1).toNat +
      2 ^ 128 * ((carryL p.2 q.2).toNat + (carryL (p.2 + q.2) (carryL p.1 q.1)).toNat) = valP p + valP q := by
    unfold valP; omega
  have hw_eq (a b : Word) (k : Bool) (ha : a = 0#64 ∨ a = 1#64) (hb : b = 0#64 ∨ b = 1#64) :
      (0#64 - ((a ||| b) ||| ((if k then 1#64 else 0#64) ^^^ 1#64))) &&& 159#64 =
        if a = 0#64 ∧ b = 0#64 ∧ k = true then 0#64 else 159#64 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases k <;> decide
  unfold rawAddP; dsimp only; rw [flagP_eq, hw_eq _ _ _ hc1 hc2]
  have hlt128 : ∀ (lo hi : Word), lo.toNat + 2 ^ 64 * hi.toNat < P_D → valP (lo, hi) < P_D := fun _ _ h => h
  have hadd159 (lo hi : Word) :
      (lo + 159#64).toNat + 2 ^ 64 * (carryL lo 159#64).toNat = lo.toNat + 159 := carryL_val lo 159#64
  rcases hc1 with e1 | e1 <;> rcases hc2 with e2 | e2 <;> cases hk : keepP (p.1 + q.1, p.2 + q.2 + carryL p.1 q.1)
  ·
    rw [e1, e2] at hsum; simp only [BitVec.reduceToNat] at hsum
    simp only [e1, e2, hk, Bool.false_eq_true, and_false, if_false]
    have hlt : ¬ ((p.1 + q.1).toNat + 2 ^ 64 * (p.2 + q.2 + carryL p.1 q.1).toNat < P_D) := by
      simpa [keepP, valP] using hk
    have h3 := hadd159 (p.1 + q.1) (p.2 + q.2 + carryL p.1 q.1)
    have hhi_eq : (p.2 + q.2 + carryL p.1 q.1).toNat = 2 ^ 64 - 1 := by simp only [P_D] at hlt; omega
    have hc3 : carryL (p.1 + q.1) 159#64 = 1#64 := by
      simp only [P_D] at hlt; unfold carryL BitVec.ult; simp only [BitVec.toNat_add, BitVec.reduceToNat]
      rw [if_pos]; simp only [decide_eq_true_eq]; omega
    simp only [valP, hc3, BitVec.toNat_add, BitVec.reduceToNat, hhi_eq] at h3 ⊢
    simp only [valP, P_D] at hsum hp hq hlt ⊢; omega
  ·
    rw [e1, e2] at hsum; simp only [BitVec.reduceToNat] at hsum
    simp only [e1, e2, hk, and_self, if_true]
    have hlt : (p.1 + q.1).toNat + 2 ^ 64 * (p.2 + q.2 + carryL p.1 q.1).toNat < P_D := by
      simpa [keepP, valP] using hk
    have hc3 : carryL (p.1 + q.1) 0#64 = 0#64 := by simp [carryL, BitVec.ult]
    simp only [hc3, BitVec.add_zero]
    simp only [valP, P_D] at hsum hlt hp hq ⊢; omega
  ·
    have hlt : ¬ ((p.1 + q.1).toNat + 2 ^ 64 * (p.2 + q.2 + carryL p.1 q.1).toNat < P_D) := by
      simpa [keepP, valP] using hk
    have hhi0 : (p.2 + q.2 + carryL p.1 q.1).toNat = 0 := by
      rw [e2] at h2; rcases hc0 with e0 | e0 <;> (have := h2; rw [e0] at this; simp only [BitVec.reduceToNat] at this; rw [e0]; omega)
    simp only [P_D] at hlt; omega
  ·
    rw [e1, e2] at hsum; simp only [BitVec.reduceToNat] at hsum
    simp only [e1, e2, hk, show ¬ (1#64 = 0#64) by decide, false_and, and_false, if_false]
    have h3 := hadd159 (p.1 + q.1) (p.2 + q.2 + carryL p.1 q.1)
    have hc3 : carryL (p.1 + q.1) 159#64 = 0#64 ∨ carryL (p.1 + q.1) 159#64 = 1#64 := by unfold carryL; split <;> simp
    have hhi0 : (p.2 + q.2 + carryL p.1 q.1).toNat = 0 := by
      rw [e2] at h2; rcases hc0 with e0 | e0 <;> (have := h2; rw [e0] at this; simp only [BitVec.reduceToNat] at this; rw [e0]; omega)
    rcases hc3 with e3 | e3 <;>
      simp only [valP, e3, BitVec.toNat_add, BitVec.reduceToNat, hhi0] at h3 ⊢ <;>
      simp only [valP, P_D] at hsum hp hq ⊢ <;> omega
  ·
    rw [e1, e2] at hsum; simp only [BitVec.reduceToNat] at hsum
    have hlt : ¬ ((p.1 + q.1).toNat + 2 ^ 64 * (p.2 + q.2 + carryL p.1 q.1).toNat < P_D) := by
      simpa [keepP, valP] using hk
    simp only [valP, P_D] at hsum hlt hp hq; omega
  ·
    rw [e1, e2] at hsum; simp only [BitVec.reduceToNat] at hsum
    simp only [e1, e2, hk, show ¬ (1#64 = 0#64) by decide, false_and, if_false]
    have h3 := carryL_val (p.1 + q.1) 159#64
    simp only [BitVec.reduceToNat] at h3
    have h4 : ((p.2 + q.2 + carryL p.1 q.1) + carryL (p.1 + q.1) 159#64).toNat =
        (p.2 + q.2 + carryL p.1 q.1).toNat + (carryL (p.1 + q.1) 159#64).toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
      simp only [valP, P_D] at hsum hp hq; omega
    unfold valP; dsimp only; rw [h4]
    simp only [valP, P_D] at hsum hp hq ⊢; omega
  ·
    rcases hc0 with e0 | e0 <;> rw [e2, e0] at h2 <;> rw [e1] at h1 <;> simp only [BitVec.reduceToNat] at h1 h2 <;> omega
  ·
    rcases hc0 with e0 | e0 <;> rw [e2, e0] at h2 <;> rw [e1] at h1 <;> simp only [BitVec.reduceToNat] at h1 h2 <;> omega

def updateP : List Pair → List Pair
  | [] => []
  | [x] => [x]
  | x :: y :: xs => rawAddP x y :: updateP (y :: xs)

theorem updateP_length : ∀ ps : List Pair, (updateP ps).length = ps.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: xs => by rw [updateP, List.length_cons, updateP_length (y :: xs)]; rfl

theorem updateP_ok : ∀ {ps : List Pair}, (∀ p ∈ ps, valP p < P_D) →
    (updateP ps).map valP = diffStep (ps.map valP) ∧ ∀ p ∈ updateP ps, valP p < P_D
  | [], _ => ⟨rfl, fun _ h => by simp [updateP] at h⟩
  | [x], h => ⟨rfl, fun p hp => by simp [updateP] at hp; subst hp; exact h _ (by simp)⟩
  | x :: y :: xs, h => by
    have hx : valP x < P_D := h _ (by simp)
    have hy : valP y < P_D := h _ (by simp)
    have ⟨h1, h2⟩ := updateP_ok (ps := y :: xs) fun p hp => h _ (by simp [hp])
    refine ⟨?_, ?_⟩
    · simp only [updateP, List.map_cons, diffStep, rawAddP_val hx hy, h1]
    · intro p hp
      simp only [updateP, List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [rawAddP_val hx hy]; exact Nat.mod_lt _ (by decide)
      · exact h2 p hp

def pairNode (p : Pair) : Node := seedNode (BitVec.ofNat 128 (valP p))

def outputsP : Nat → List Pair → List Node
  | 0, _ => []
  | 1, ps => [pairNode (ps.headD (0#64, 0#64))]
  | n + 2, ps => pairNode (ps.headD (0#64, 0#64)) :: outputsP (n + 1) (updateP ps)

theorem outputsP_eq : ∀ (n : Nat) (ps : List Pair), (∀ p ∈ ps, valP p < P_D) →
    outputsP n ps = seedRow n (ps.map valP)
  | 0, _, _ => rfl
  | 1, ps, _ => by
    cases ps <;> simp [outputsP, seedRow, pairNode, valP]
  | n + 2, ps, h => by
    have ⟨h1, h2⟩ := updateP_ok h
    have hhd : valP (ps.headD (0#64, 0#64)) = (ps.map valP).headD 0 := by cases ps <;> simp [valP]
    rw [outputsP, seedRow, pairNode, hhd, outputsP_eq (n + 1) (updateP ps) h2, h1]

def limbs2 (a : BitVec 256) : Pair × Pair :=
  ((a.extractLsb' 0 64, a.extractLsb' 64 64), (a.extractLsb' 128 64, a.extractLsb' 192 64))

def halves (xs : List (BitVec 256)) : List Pair :=
  xs.flatMap fun a => [(limbs2 a).1, (limbs2 a).2]

theorem halves_length (xs : List (BitVec 256)) : (halves xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [halves, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega

theorem halves_val (xs : List (BitVec 256)) :
    (halves xs).map valP = xs.flatMap fun a => [(a.extractLsb' 0 128).toNat, (a.extractLsb' 128 128).toNat] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [halves, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, ih]
    congr 1; congr 1
    · simp only [limbs2, valP, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
    · congr 1; simp only [limbs2, valP, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega

def compactP (xs : List (BitVec 256)) : List Pair :=
  let ds := (halves xs).filter keepP
  ds ++ List.replicate (2 * D_CALLS - ds.length) (0#64, 0#64)

theorem compactP_spec (xs : List (BitVec 256)) (hx : xs.length = D_CALLS) :
    (compactP xs).length = 126 ∧ (compactP xs).map valP = seedDiffs xs ∧
      ∀ p ∈ compactP xs, valP p < P_D := by
  have hl : (halves xs).length = 2 * D_CALLS := by rw [halves_length, hx]
  have hf : ((halves xs).filter keepP).length ≤ 2 * D_CALLS := hl ▸ List.length_filter_le keepP (halves xs)
  have hmap : ((halves xs).filter keepP).map valP =
      ((halves xs).map valP).filter (· < P_D) := by
    induction (halves xs) with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.filter_cons, List.map_cons, keepP]
      by_cases h : valP p < P_D <;> simp [h, ih]
  refine ⟨?_, ?_, ?_⟩
  · simp only [compactP, List.length_append, List.length_replicate, D_CALLS] at hf ⊢; omega
  · simp only [compactP, seedDiffs, List.map_append, hmap, halves_val, List.map_replicate,
      show valP (0#64, 0#64) = 0 from rfl]
    rw [← List.length_map (f := valP), hmap, halves_val]
  · intro p hp
    simp only [compactP, List.mem_append, List.mem_filter, List.mem_replicate] at hp
    rcases hp with ⟨_, h⟩ | ⟨_, rfl⟩
    · simpa [keepP] using h
    · simp [valP, P_D]

def readPair (s : MachineState) (a : Word) : Pair := (s.getMem a, s.getMem (a + 8#64))

def storePair (s t : MachineState) (a : Word) (p : Pair) : Prop :=
  ∀ x, t.getMem x = if x = a + 8#64 then p.2 else if x = a then p.1 else s.getMem x

def Cells (s : MachineState) (a : Nat) : List Pair → Prop
  | [] => True
  | p :: ps => readPair s (W a) = p ∧ Cells s (a + 16) ps

def Nodes (s : MachineState) (a : Nat) : List Node → Prop
  | [] => True
  | nd :: ns => pairNode (readPair s (W a)) = nd ∧ Nodes s (a + 16) ns

theorem Cells.frame {s t : MachineState} {ps : List Pair} {a : Nat}
    (h : Cells s a ps) (hl : a + 16 * ps.length ≤ 0x1000000)
    (he : ∀ x : Word, a ≤ x.toNat → x.toNat < a + 16 * ps.length → t.getMem x = s.getMem x) :
    Cells t a ps := by
  induction ps generalizing a with
  | nil => trivial
  | cons p ps ih =>
    rw [Cells] at h ⊢
    rw [List.length_cons] at hl he
    have e0 : (W a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
    have e8 : (W a + 8#64).toNat = a + 8 := by rw [bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by omega)
    exact ⟨by unfold readPair; rw [he _ (by omega) (by omega), he (W a + 8#64) (by omega) (by omega)]; exact h.1,
      ih h.2 (by omega) fun x l u => he x (by omega) (by omega)⟩

theorem storePair_out {s t : MachineState} {p : Pair} {a : Nat}
    (h : storePair s t (W a) p) (ha : a + 16 ≤ 0x1000000) :
    readPair t (W a) = p ∧ MemEqOutside [(a, a + 16)] s t := by
  have e0 : (W a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have e8 : (W a + 8#64).toNat = a + 8 := by rw [bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by omega)
  have ne : W a ≠ W a + 8#64 := by intro e; rw [e] at e0; omega
  refine ⟨by unfold readPair; rw [h, h, if_neg ne, if_pos rfl, if_pos rfl], fun x hx => ?_⟩
  have hx := hx _ (List.mem_singleton.mpr rfl)
  rw [h, if_neg (show x ≠ W a + 8#64 by rintro rfl; omega),
    if_neg (show x ≠ W a by rintro rfl; omega)]

theorem readPair_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} (hm : MemEqOutside rs s t)
    (ha : a + 16 ≤ 2 ^ 64) (hr : ∀ r ∈ rs, a + 16 ≤ r.1 ∨ r.2 ≤ a) :
    readPair t (W a) = readPair s (W a) := by
  unfold readPair
  have h0 := pmem hm (a := a) (by omega) fun r h => by have := hr r h; omega
  have h8 := pmem hm (a := a + 8) (by omega) fun r h => by have := hr r h; omega
  rw [bv_ofNat_add]
  exact Prod.ext h0 h8

theorem cells_push {s : MachineState} {a : Nat} {ps qs : List Pair}
    (h1 : Cells s a ps) (h2 : Cells s (a + 16 * ps.length) qs) : Cells s a (ps ++ qs) := by
  induction ps generalizing a with
  | nil => simpa using h2
  | cons p ps ih =>
    rw [List.cons_append, Cells]
    exact ⟨h1.1, ih h1.2 (by rw [List.length_cons] at h2; convert h2 using 1; omega)⟩

theorem dNodes {s : MachineState} {ns : List Node} {a i : Nat} (h : Nodes s a ns) (hi : i < ns.length) :
    W2At s (W (a + 16 * i)) (ns.getD i 0).toNat ∧ (ns.getD i 0).toNat < 2 ^ 128 := by
  induction ns generalizing i a with
  | nil => simp at hi
  | cons n ns ih =>
    rw [Nodes] at h
    cases i with
    | zero =>
      have hv := valP_lt (readPair s (W a))
      rw [List.getD_cons_zero, ← h.1, Nat.mul_zero, Nat.add_zero, pairNode, seedNode,
        BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
        Nat.mod_eq_of_lt (by omega)]
      refine ⟨⟨?_, ?_⟩, hv⟩
      · apply BitVec.eq_of_toNat_eq
        have := (s.getMem (W a)).isLt
        simp only [BitVec.toNat_ofNat, valP, readPair]; omega
      · rw [bv_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        have := (s.getMem (W a)).isLt; have := (s.getMem (W a + 8#64)).isLt
        simp only [BitVec.toNat_ofNat, valP, readPair, bv_ofNat_add]; omega
    | succ i =>
      rw [List.getD_cons_succ, show a + 16 * (i + 1) = a + 16 + 16 * i by omega]
      exact ih h.2 (by simp at hi; omega)

theorem seedRow_length (n : Nat) (ds : List Nat) : (seedRow n ds).length = n := by
  induction n generalizing ds with
  | zero => rfl
  | succ n ih => cases n with
    | zero => rfl
    | succ n => rw [seedRow, List.length_cons, ih]

pblock bSInit 3 20
pblock bSStore 23 1
pblock bSBack 25 3
pblock bSCmpStart 28 2
pblock bSCmp 30 11
pblock bSPadChk 41 1
pblock bSPad 42 4
pblock bSEmitInit 46 4
pblock bSEmit 50 7
pblock bSRead 57 4
pblock bSAdd 61 17
pblock bSStoreU 78 4
pblock bSBackE 82 1
pblock bExit 83 1

abbrev seedR : List (Nat × Nat) := [(0x1000, 0x1060), (0x40000, 0x60000)]

def sPtr (i : Nat) : Nat := 0x40000 + 32 * i
def sHdr (i : Nat) : Word := packHdr0 TAG_PRF 1 14 i 0 0 0

structure SPrfSt (u : MachineState) (seed : BitVec 128) (pos i : Nat) : Prop where
  pc : u.pc = pcP (if i < D_CALLS then 23 else 28)
  x5 : u.getReg .x5 = 0#64
  x10 : u.getReg .x10 = 0x1000#64
  x11 : u.getReg .x11 = 64#64
  x12 : u.getReg .x12 = W (sPtr i)
  x13 : u.getReg .x13 = 0x407e0#64
  x14 : u.getReg .x14 = sHdr i
  x15 : u.getReg .x15 = 0x10000#64
  w1 : u.getMem 0x1008#64 = W pos
  w2 : u.getMem 0x1010#64 = seed.extractLsb' 0 64
  w3 : u.getMem 0x1018#64 = seed.extractLsb' 64 64
  pad : u.getMem 0x1020#64 = 0#64 ∧ u.getMem 0x1028#64 = 0#64 ∧
        u.getMem 0x1030#64 = 0#64 ∧ u.getMem 0x1038#64 = 0#64

theorem sInit_run (hc : Pa im) {s : MachineState} {seed : BitVec 128} {pos : Nat}
    (hpc : s.pc = pcP 3) (hpos : s.getMem 0x10e0#64 = W pos) (hsk : SkSeedInMem s seed) :
    ∃ u, Steps im s 20 20 u ∧ SPrfSt u seed pos 0 ∧ PFr callerClob seedR s u := by
  have st := pblk bSInit hc (by decide) hpc (by pev [bSInit.res])
  let u := bSInit.res.toState s
  have hmem : ∀ x, u.getMem x = memEval s bSInit.res.st.mem x := fun _ => rfl
  refine ⟨u, st, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    SymState.regsPreserved rfl s _, fun x hx => ?_⟩
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval, hpos]
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval, hsk.1]
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval, hsk.2]
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval]
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval]
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval]
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval]
  · have h0 := hx (0x1000, 0x1060) (by simp [seedR])
    rw [hmem]; refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [bSInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; rintro rfl; revert h0; decide)

structure SPrfLoop (s : MachineState) (seed : BitVec 128) (pos i : Nat) (xs : List (BitVec 256)) (u : MachineState) : Prop where
  st : SPrfSt u seed pos i
  cells : Cells u 0x40000 (halves xs)
  fr : PFr callerClob seedR s u

theorem sPrf_turn (hc : Pa im) {s u : MachineState} {seed : BitVec 128} {pos i : Nat} {xs : List (BitVec 256)}
    (hp : pos < 2 ^ 40) (hi : i < D_CALLS) (hlen : xs.length = i) (inv : SPrfLoop s seed pos i xs u) :
    PRun im u (hQuery (wireBgsPrf pos 14 0 i seed)) 5 1 fun t a => SPrfLoop s seed pos (i + 1) (xs ++ [a]) t := by
  have g := inv.st
  have hpc := g.pc; rw [if_pos hi] at hpc
  have st1 := pblk bSStore hc (by decide) hpc (by pev [bSStore.res, g.x10]; decide)
  let v := bSStore.res.toState u
  have vp : v.pc = pcP 24 := rfl
  have vf : fetch im v = some (.base .ECALL) :=
    (CodeAt.fetch_at hc.1 24 0x00000073#32 rfl v vp).trans decode_ecall
  have vm : ∀ x, x ≠ 0x1000#64 → v.getMem x = u.getMem x := fun x hx => by
    simp [v, Result.toState_getMem, bSStore.res, memEval, Addr.eval, E.eval, g.x10, hx, Ne.symm hx]
  have v0 : v.getMem 0x1000#64 = sHdr i := by
    simp [v, Result.toState_getMem, bSStore.res, memEval, Addr.eval, E.eval, g.x10, g.x14]
  have v12 : v.getReg .x12 = W (sPtr i) := g.x12
  have hbnd : sPtr i + 32 ≤ 0x407e0 := by unfold D_CALLS at hi; unfold sPtr; omega
  have va := hashArgumentsValid_of v 0x1000#64 _ 1 g.x10 g.x11 v12 le_rfl (by decide) (by decide)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold sPtr; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
  have hq : hashInput v = wireBgsPrf pos 14 0 i seed := by
    unfold wireBgsPrf wirePrf
    rw [show bgsWord1 pos 0 0 = pos by simp [bgsWord1]; exact hp]
    apply hashInput_eq_mkQuery v 0x1000#64 1 le_rfl _ g.x10 g.x11 (by decide) (by decide)
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v0
    · exact (vm _ (by decide)).trans g.w1
    · exact (vm _ (by decide)).trans g.w2
    · exact (vm _ (by decide)).trans g.w3
    · exact (vm _ (by decide)).trans g.pad.1
    · exact (vm _ (by decide)).trans g.pad.2.1
    · exact (vm _ (by decide)).trans g.pad.2.2.1
    · exact (vm _ (by decide)).trans g.pad.2.2.2
  have hrun : PRun im v (hQuery (wireBgsPrf pos 14 0 i seed)) 1 1 fun z a => z = writeHash v a :=
    (SimRun.of_hash vf g.x5 va hq).conseq le_rfl fun _ _ _ ⟨eq, hcost⟩ _ =>
      ⟨eq, by rw [hcost]; simp only [Cost, wireBgsPrf, wirePrf, mkQuery_blocks]; omega⟩
  refine PRun.steps st1 le_rfl (PRun.andThen (c := 3) hrun ?_)
  rintro _ a rfl
  let z := writeHash v a
  have zp : z.pc = pcP 25 := by rw [show z = _ from rfl, writeHash_pc, vp]; rfl
  have rz : ∀ r, z.getReg r = u.getReg r := fun r =>
    (writeHash_getReg v a r).trans (SymState.regsPreserved (clob := []) rfl u _ r (by simp))
  have st2 := pblk bSBack hc (by decide) zp trivial
  let t := bSBack.res.toState z
  have tm : ∀ x, t.getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  have tmem : ∀ x : Word, x ≠ 0x1000#64 → (x.toNat < sPtr i ∨ sPtr i + 32 ≤ x.toNat) → t.getMem x = u.getMem x := by
    intro x hx hn
    rw [tm, ← vm x hx]
    apply writeHash_getMem_ne
    all_goals rw [v12]; rintro rfl
    all_goals simp only [W, bv_ofNat_add, bv_ofNat_toNat_of_lt (show sPtr i < 2 ^ 64 by omega)] at hn
    all_goals try rw [bv_ofNat_toNat_of_lt (by omega)] at hn
    all_goals omega
  have buf : ∀ x : Word, 0x1008 ≤ x.toNat → x.toNat < 0x1040 → t.getMem x = u.getMem x :=
    fun x h1 h2 => tmem x (by rintro rfl; revert h1; decide) (by unfold sPtr; omega)
  have h14 : sHdr i + 0x10000#64 = sHdr (i + 1) := by
    clear * - hi; unfold sHdr D_CALLS at *; revert i; decide +kernel
  refine ⟨t, 3, le_rfl, st2, ⟨⟨?_, (rz _).trans g.x5, (rz _).trans g.x10, (rz _).trans g.x11, ?_,
    (rz _).trans g.x13, ?_, (rz _).trans g.x15,
    (buf _ (by decide) (by decide)).trans g.w1, (buf _ (by decide) (by decide)).trans g.w2,
    (buf _ (by decide) (by decide)).trans g.w3,
    ⟨(buf _ (by decide) (by decide)).trans g.pad.1, (buf _ (by decide) (by decide)).trans g.pad.2.1,
     (buf _ (by decide) (by decide)).trans g.pad.2.2.1, (buf _ (by decide) (by decide)).trans g.pad.2.2.2⟩⟩,
    ?_, ?_, ?_⟩⟩
  · pev [t, bSBack.res, rz, g.x12, g.x13, bv_ofNat_add, sPtr, D_CALLS]
    clear * - hi; revert i; decide +kernel
  · pev [t, bSBack.res, rz, g.x12, bv_ofNat_add]; apply congrArg W; unfold sPtr; omega
  · pev [t, bSBack.res, rz, g.x14, g.x15]; exact h14
  · rw [show halves (xs ++ [a]) = halves xs ++ halves [a] by simp [halves]]
    refine cells_push (inv.cells.frame (by rw [halves_length, hlen]; unfold D_CALLS at hi; omega) fun x h1 h2 =>
      tmem x (by rintro rfl; revert h1; decide) (by rw [halves_length, hlen] at h2; unfold sPtr; omega)) ?_
    rw [halves_length, hlen, show 0x40000 + 16 * (2 * i) = sPtr i by unfold sPtr; omega]
    have hw := writeHash_getMem_words v a
    rw [v12] at hw
    have ha16 : W (sPtr i + 16) = W (sPtr i) + 16#64 := (bv_ofNat_add _ 16).symm
    have ha24 : W (sPtr i) + 16#64 + 8#64 = W (sPtr i) + 24#64 := by rw [BitVec.add_assoc]; rfl
    change readPair t (W (sPtr i)) = _ ∧ readPair t (W (sPtr i + 16)) = _ ∧ True
    simp only [readPair, tm, z, ha16, ha24, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, limbs2, and_true]
  · intro r hr
    exact (SymState.regsPreserved (clob := callerClob) rfl z _ r hr).trans ((rz r).trans (inv.fr.1 r hr))
  · intro x hx
    have h1 := hx (0x1000, 0x1060) (by simp [seedR])
    have h2 := hx (0x40000, 0x60000) (by simp [seedR])
    exact (tmem x (by rintro rfl; revert h1; decide) (by unfold sPtr at *; omega)).trans (inv.fr.2 x hx)

theorem sCmp_step (hc : Pa im) {s : MachineState} (hpc : s.pc = pcP 30) {a b : Nat}
    (h10 : s.getReg .x10 = W a) (h11 : s.getReg .x11 = W b)
    (ha8 : a % 8 = 0) (hb8 : b % 8 = 0) (ha : a + 16 ≤ 0x1000000) (hb : b + 16 ≤ 0x1000000) :
    ∃ t, Steps im s 11 11 t ∧
      t.pc = (if W (a + 16) = s.getReg .x13 then pcP 41 else pcP 30) ∧
      t.getReg .x10 = W (a + 16) ∧
      t.getReg .x11 = W (b + if keepP (readPair s (W a)) then 16 else 0) ∧
      storePair s t (W b) (readPair s (W a)) ∧ RegsPreserved [.x10, .x11, .x14, .x15, .x16, .x17] s t := by
  have st := pblk bSCmp hc (by decide) hpc (by
    pev [bSCmp.res, h10, h11, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav hb8 (by omega), pav (by omega) (by omega), pav ha8 (by omega)⟩)
  let t := bSCmp.res.toState s
  refine ⟨t, st, ?_, ?_, ?_, fun x => ?_, SymState.regsPreserved rfl s _⟩
  · pev [t, bSCmp.res, h10, bv_ofNat_add]
    by_cases e : W (a + 16) = s.getReg .x13 <;> simp [e] <;> rfl
  · pev [t, bSCmp.res, h10, bv_ofNat_add]
  · have hfl : ((if (s.getMem (W a)).ult 18446744073709551457#64 then (1 : Word) else 0) |||
        (if (s.getMem (W a + 8#64)).ult 18446744073709551615#64 then (1 : Word) else 0)) <<< 4 =
        W (if keepP (readPair s (W a)) then 16 else 0) := by
      have := flagP_eq (s.getMem (W a)) (s.getMem (W a + 8#64))
      unfold flagP ltBit at this
      rw [show (1 : Word) = 1#64 from rfl, show (0 : Word) = 0#64 from rfl, this]
      unfold readPair; split <;> rfl
    pev [t, bSCmp.res, h10, h11]
    rw [hfl, bv_ofNat_add]
  · simp only [t, Result.toState_getMem, bSCmp.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h11, readPair, BitVec.add_zero]

theorem sPad_loop (hc : Pa im) : ∀ (n : Nat) {s : MachineState} {b : Nat},
    s.pc = pcP 42 → s.getReg .x11 = W b → s.getReg .x13 = W (b + 16 * (n + 1)) →
    b % 8 = 0 → b + 16 * (n + 1) ≤ 0x1000000 →
    ∃ t, Steps im s (4 * (n + 1)) (4 * (n + 1)) t ∧ t.pc = pcP 46 ∧
      Cells t b (List.replicate (n + 1) (0#64, 0#64)) ∧
      PFr callerClob [(b, b + 16 * (n + 1))] s t
  | 0, s, b, hpc, h11, h13, hb8, hb => by
    have st := pblk bSPad hc (by decide) hpc (by
      pev [bSPad.res, h11, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav hb8 (by omega)⟩)
    let t := bSPad.res.toState s
    have hsp : storePair s t (W b) (0#64, 0#64) := fun x => by
      simp only [t, Result.toState_getMem, bSPad.res, memEval, Addr.eval, E.eval, h11, BitVec.add_zero]
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    refine ⟨t, st, ?_, ⟨hr, trivial⟩, SymState.regsPreserved rfl s _, hm⟩
    pev [t, bSPad.res, h11, h13, bv_ofNat_add]; simp; rfl
  | n + 1, s, b, hpc, h11, h13, hb8, hb => by
    have st := pblk bSPad hc (by decide) hpc (by
      pev [bSPad.res, h11, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav hb8 (by omega)⟩)
    let u := bSPad.res.toState s
    have ru : RegsPreserved [.x11] s u := SymState.regsPreserved rfl s _
    have hsp : storePair s u (W b) (0#64, 0#64) := fun x => by
      simp only [u, Result.toState_getMem, bSPad.res, memEval, Addr.eval, E.eval, h11, BitVec.add_zero]
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    have up : u.pc = pcP 42 := by
      pev [u, bSPad.res, h11, h13, bv_ofNat_add, pne (show b + 16 < 2 ^ 64 by omega) (show b + 16 * (n + 1 + 1) < 2 ^ 64 by omega)]
      rw [if_pos (by simp)]; rfl
    have u11 : u.getReg .x11 = W (b + 16) := by pev [u, bSPad.res, h11, bv_ofNat_add]
    have u13 : u.getReg .x13 = W (b + 16 + 16 * (n + 1)) := by
      rw [ru .x13 (by decide), h13]; congr 1; omega
    obtain ⟨t, st2, tp, tc, tf⟩ := sPad_loop hc n up u11 u13 (by omega) (by omega)
    have hsteps := st.trans st2
    change Steps im s (4 + 4 * (n + 1)) (4 + 4 * (n + 1)) t at hsteps
    rw [show 4 + 4 * (n + 1) = 4 * (n + 1 + 1) by omega] at hsteps
    refine ⟨t, hsteps, tp, ?_, ?_⟩
    · rw [List.replicate_succ, Cells]
      refine ⟨?_, tc⟩
      unfold readPair
      rw [pmem tf.2 (by omega) (by simp), bv_ofNat_add, pmem tf.2 (by omega) (by simp), ← bv_ofNat_add]
      exact hr
    · exact (PFr.weaken ⟨ru, hm⟩ (by decide)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * (n + 1 + 1)), by simp, le_rfl, by omega⟩)).trans
        (tf.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * (n + 1 + 1)), by simp, by omega, by omega⟩))

theorem sCompact_loop (hc : Pa im) : ∀ (ps : List Pair) {s : MachineState} {a b n : Nat},
    s.pc = pcP (if ps = [] then 41 else 30) → s.getReg .x10 = W a → s.getReg .x11 = W b →
    s.getReg .x13 = W (b + 16 * n) → a % 8 = 0 → b % 8 = 0 → b ≤ a →
    a + 16 * ps.length = b + 16 * n → b + 16 * n ≤ 0x1000000 → Cells s a ps →
    ∃ t k, k ≤ 11 * ps.length + 1 + 4 * (n - (ps.filter keepP).length) ∧
      Steps im s k k t ∧ t.pc = pcP 46 ∧
      Cells t b (ps.filter keepP ++ List.replicate (n - (ps.filter keepP).length) (0#64, 0#64)) ∧
      PFr callerClob [(b, b + 16 * n)] s t
  | [], s, a, b, n, hpc, _, h11, h13, _, hb8, _, _, hb, _ => by
    simp only [if_true] at hpc
    have st := pblk bSPadChk hc (by decide) hpc trivial
    let u := bSPadChk.res.toState s
    have fu : PFr callerClob [(b, b + 16 * n)] s u := pfrR rfl rfl _
    cases n with
    | zero =>
      refine ⟨u, 1, by decide, st, ?_, trivial, fu⟩
      pev [u, bSPadChk.res, h11, h13]; simp; rfl
    | succ n =>
      have up : u.pc = pcP 42 := by
        pev [u, bSPadChk.res, h11, h13]
        rw [if_neg (by rw [beq_iff_eq, pinj (by omega) (by omega)]; omega)]
        rfl
      obtain ⟨t, st2, tp, tc, tf⟩ := sPad_loop hc n up h11 h13 hb8 hb
      exact ⟨t, 1 + 4 * (n + 1), by simp, st.trans st2, tp, by simpa using tc, fu.trans tf⟩
  | p :: ps, s, a, b, n, hpc, h10, h11, h13, ha8, hb8, hba, heq, hb, hcs => by
    simp only [List.cons_ne_nil, if_false] at hpc
    simp only [List.length_cons] at heq
    obtain ⟨u, st1, up, u10, u11, usp, urg⟩ := sCmp_step hc hpc h10 h11 ha8 hb8 (by omega) (by omega)
    rw [Cells] at hcs
    rw [hcs.1] at u11 usp
    obtain ⟨hr, hm⟩ := storePair_out usp (by omega)
    have tail := hcs.2.frame (by omega) fun x l _ => hm x (by simp; omega)
    have up' : u.pc = pcP (if ps = [] then 41 else 30) := by
      rw [up, h13]
      by_cases e : ps = []
      · subst ps; simp only [List.length_nil] at heq
        rw [show b + 16 * n = a + 16 by omega, if_pos rfl, if_pos rfl]
      · have := List.length_pos_iff.mpr e
        rw [if_neg (by rw [pinj (by omega) (by omega)]; omega), if_neg e]
    have hfl := List.length_filter_le keepP ps
    have fu : PFr callerClob [(b, b + 16 * n)] s u :=
      PFr.weaken ⟨urg, hm⟩ (by decide) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * n), by simp, le_rfl, by omega⟩)
    cases hk : keepP p with
    | false =>
      simp only [hk, Bool.false_eq_true, if_false, Nat.add_zero] at u11
      obtain ⟨t, k, hk', st2, tp, tc, tf⟩ :=
        sCompact_loop hc ps up' u10 u11 ((urg .x13 (by decide)).trans h13) (by omega) hb8 (by omega) (by omega) hb tail
      simp only [List.filter_cons, hk, Bool.false_eq_true, if_false]
      exact ⟨t, 11 + k, by simp only [List.length_cons]; omega, st1.trans st2, tp, tc, fu.trans tf⟩
    | true =>
      simp only [hk, if_true] at u11
      have en : b + 16 * n = b + 16 + 16 * (n - 1) := by omega
      obtain ⟨t, k, hk', st2, tp, tc, tf⟩ :=
        sCompact_loop hc ps (n := n - 1) up' u10 u11 (by rw [urg .x13 (by decide), h13, ← en])
          (by omega) (by omega) (by omega) (by omega) (by omega) tail
      simp only [List.filter_cons, hk, if_true, List.length_cons, List.cons_append]
      rw [show n - ((ps.filter keepP).length + 1) = n - 1 - (ps.filter keepP).length by omega]
      refine ⟨t, 11 + k, by omega, st1.trans st2, tp, ⟨?_, tc⟩,
        fu.trans (tf.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * n), by simp, by omega, by omega⟩))⟩
      unfold readPair
      rw [pmem tf.2 (by omega) (by simp), bv_ofNat_add, pmem tf.2 (by omega) (by simp), ← bv_ofNat_add]
      exact hr

theorem sPair_step (hc : Pa im) {s : MachineState} (hpc : s.pc = pcP 57) {a : Nat}
    (h10 : s.getReg .x10 = W a) (ha8 : a % 8 = 0) (ha : a + 32 ≤ 0x1000000) :
    ∃ t, Steps im s 25 25 t ∧
      t.pc = (if W (a + 16) = s.getReg .x11 then pcP 82 else pcP 57) ∧
      t.getReg .x10 = W (a + 16) ∧
      storePair s t (W a) (rawAddP (readPair s (W a)) (readPair s (W (a + 16)))) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s t := by
  have st1 := pblk bSRead hc (by decide) hpc (by
    pev [bSRead.res, h10, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega), pav ha8 (by omega)⟩)
  let u := bSRead.res.toState s
  have ru : RegsPreserved [.x14, .x15, .x16, .x17] s u := SymState.regsPreserved rfl s _
  have st2 := pblk bSAdd hc (by decide) (s := u) rfl trivial
  let v := bSAdd.res.toState u
  have rv : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] u v := SymState.regsPreserved rfl u _
  have v10 : v.getReg .x10 = W a := (rv .x10 (by decide)).trans ((ru .x10 (by decide)).trans h10)
  have v11 : v.getReg .x11 = s.getReg .x11 := (rv .x11 (by decide)).trans (ru .x11 (by decide))
  have st3 := pblk bSStoreU hc (by decide) (s := v) rfl (by
    pev [bSStoreU.res, v10, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav ha8 (by omega)⟩)
  let t := bSStoreU.res.toState v
  have rt : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
  have hadd : (v.getReg .x7, v.getReg .x29) = rawAddP (readPair s (W a)) (readPair s (W (a + 16))) := by
    have hu14 : u.getReg .x14 = s.getMem (W a) := by pev [u, bSRead.res, h10]
    have hu15 : u.getReg .x15 = s.getMem (W a + 8#64) := by pev [u, bSRead.res, h10]
    have hu16 : u.getReg .x16 = s.getMem (W (a + 16)) := by pev [u, bSRead.res, h10, bv_ofNat_add]
    have hu17 : u.getReg .x17 = s.getMem (W (a + 16) + 8#64) := by
      pev [u, bSRead.res, h10, bv_ofNat_add]
    change (bSAdd.res.toState u |>.getReg .x7, bSAdd.res.toState u |>.getReg .x29) = _
    pev [bSAdd.res, hu14, hu15, hu16, hu17]
    rfl
  refine ⟨t, (st1.trans st2).trans st3, ?_, ?_, fun x => ?_,
    (ru.trans (c := [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30]) rv (by decide) (by decide)).trans
      rt (by decide) (by decide)⟩
  · pev [t, bSStoreU.res, v10, v11, bv_ofNat_add]
    by_cases e : W (a + 16) = s.getReg .x11 <;> simp [e] <;> rfl
  · pev [t, bSStoreU.res, v10, bv_ofNat_add]
  · have h1 : v.getReg .x7 = (rawAddP (readPair s (W a)) (readPair s (W (a + 16)))).1 := congrArg Prod.fst hadd
    have h2 : v.getReg .x29 = (rawAddP (readPair s (W a)) (readPair s (W (a + 16)))).2 := congrArg Prod.snd hadd
    simp only [t, Result.toState_getMem, bSStoreU.res, memEval, Addr.eval, E.eval, v10, BitVec.add_zero]
    rw [show v.getMem x = s.getMem x from (SymState.memEq_of_nil rfl u _ x).trans (SymState.memEq_of_nil rfl s _ x), h1, h2]

theorem sUpdate_loop (hc : Pa im) : ∀ (ps : List Pair) {s : MachineState} {a : Nat} {p q : Pair},
    s.pc = pcP 57 → s.getReg .x10 = W a → s.getReg .x11 = W (a + 16 * (ps.length + 1)) →
    a % 8 = 0 → a + 16 * (ps.length + 2) ≤ 0x1000000 → Cells s a (p :: q :: ps) →
    ∃ t, Steps im s (25 * (ps.length + 1)) (25 * (ps.length + 1)) t ∧ t.pc = pcP 82 ∧
      Cells t a (updateP (p :: q :: ps)) ∧
      PFr [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30] [(a, a + 16 * (ps.length + 1))] s t
  | [], s, a, p, q, hpc, h10, h11, ha8, ha, hcs => by
    obtain ⟨t, st, tp, _, tsp, trg⟩ := sPair_step hc hpc h10 ha8 (by omega)
    rw [Cells] at hcs
    have hq1 : readPair s (W (a + 16)) = q := hcs.2.1
    rw [hcs.1, hq1] at tsp
    obtain ⟨hr, hm⟩ := storePair_out tsp (by omega)
    have tail := hcs.2.frame (by simp; omega) fun x l _ => hm x (by simp; omega)
    refine ⟨t, st, ?_, ⟨hr, tail⟩, trg, hm⟩
    rw [tp, h11]; simp
  | b :: ps, s, a, p, q, hpc, h10, h11, ha8, ha, hcs => by
    obtain ⟨u, st1, up, u10, usp, urg⟩ := sPair_step hc hpc h10 ha8 (by simp at ha; omega)
    rw [Cells] at hcs
    have hq1 : readPair s (W (a + 16)) = q := hcs.2.1
    rw [hcs.1, hq1] at usp
    obtain ⟨hr, hm⟩ := storePair_out usp (by simp at ha; omega)
    have tail := hcs.2.frame (by simp at ha ⊢; omega) fun x l _ => hm x (by simp; omega)
    have hlenb : (b :: ps).length = ps.length + 1 := rfl
    have up' : u.pc = pcP 57 := by
      rw [up, h11, if_neg (by rw [pinj (by omega) (by omega)]; omega)]
    have u11 : u.getReg .x11 = W (a + 16 + 16 * (ps.length + 1)) := by
      rw [urg .x11 (by decide), h11]; congr 1; omega
    obtain ⟨t, st2, tp, tc, tf⟩ := sUpdate_loop hc ps up' u10 u11 (by omega) (by omega) tail
    have hst := st1.trans st2
    rw [show 25 + 25 * (ps.length + 1) = 25 * ((b :: ps).length + 1) by omega] at hst
    refine ⟨t, hst, tp, ⟨?_, tc⟩, ?_⟩
    · unfold readPair
      rw [pmem tf.2 (by omega) (by simp), bv_ofNat_add, pmem tf.2 (by omega) (by simp), ← bv_ofNat_add]
      exact hr
    · exact (PFr.weaken ⟨urg, hm⟩ (fun _ h => h)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * ((b :: ps).length + 1)), by simp, le_rfl, by omega⟩)).trans
        (tf.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * ((b :: ps).length + 1)), by simp, by omega, by omega⟩))

theorem sEmit_loop (hc : Pa im) : ∀ (n : Nat) {s : MachineState} {a : Nat} {ps : List Pair},
    s.pc = pcP 50 → s.getReg .x11 = 0x407d0#64 → s.getReg .x12 = W a →
    s.getReg .x13 = W (a + 16 * (n + 1)) → a % 8 = 0 → 0x50000 ≤ a → a + 16 * (n + 1) ≤ 0x60000 →
    ps.length = 126 → Cells s 0x40000 ps →
    ∃ t, Steps im s (7 + 3133 * n) (7 + 3133 * n) t ∧ t.pc = pcP 83 ∧
      Nodes t a (outputsP (n + 1) ps) ∧ PFr callerClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1))] s t
  | 0, s, a, ps, hpc, _, h12, h13, ha8, _, ha, hlen, hcs => by
    obtain ⟨p, q, l, rfl⟩ : ∃ p q l, ps = p :: q :: l := by
      cases ps with | nil => simp at hlen | cons p ps => cases ps with | nil => simp at hlen | cons q l => exact ⟨p, q, l, rfl⟩
    have st := pblk bSEmit hc (by decide) hpc (by
      pev [bSEmit.res, h12, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav ha8 (by omega)⟩)
    let t := bSEmit.res.toState s
    have hsp : storePair s t (W a) p := fun x => by
      simp only [t, Result.toState_getMem, bSEmit.res, memEval, Addr.eval, E.eval, h12, BitVec.add_zero]
      rw [← hcs.1]; rfl
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    refine ⟨t, st, ?_, ⟨by rw [hr]; rfl, trivial⟩,
      PFr.weaken ⟨SymState.regsPreserved rfl s _, hm⟩ (fun _ h => h)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * (0 + 1)), by simp, le_rfl, le_rfl⟩)⟩
    pev [t, bSEmit.res, h12, h13, bv_ofNat_add]; simp; rfl
  | n + 1, s, a, ps, hpc, h11, h12, h13, ha8, hlo, ha, hlen, hcs => by
    obtain ⟨p, q, l, rfl⟩ : ∃ p q l, ps = p :: q :: l := by
      cases ps with | nil => simp at hlen | cons p ps => cases ps with | nil => simp at hlen | cons q l => exact ⟨p, q, l, rfl⟩
    have hll : l.length = 124 := by simp at hlen; omega
    have st1 := pblk bSEmit hc (by decide) hpc (by
      pev [bSEmit.res, h12, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav ha8 (by omega)⟩)
    let u := bSEmit.res.toState s
    have hsp : storePair s u (W a) p := fun x => by
      simp only [u, Result.toState_getMem, bSEmit.res, memEval, Addr.eval, E.eval, h12, BitVec.add_zero]
      rw [← hcs.1]; rfl
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    have ru : RegsPreserved [.x10, .x12, .x14, .x15] s u := SymState.regsPreserved rfl s _
    have up : u.pc = pcP 57 := by
      pev [u, bSEmit.res, h12, h13, bv_ofNat_add]
      rw [if_neg (by rw [beq_iff_eq, pinj (by omega) (by omega)]; omega)]
      rfl
    have u10 : u.getReg .x10 = 0x40000#64 := rfl
    have u11 : u.getReg .x11 = W (0x40000 + 16 * (l.length + 1)) := by rw [ru .x11 (by decide), h11, hll]
    have u12 : u.getReg .x12 = W (a + 16) := by pev [u, bSEmit.res, h12, bv_ofNat_add]
    have u13 : u.getReg .x13 = W (a + 16 + 16 * (n + 1)) := by
      rw [ru .x13 (by decide), h13]; congr 1; omega
    have ucs : Cells u 0x40000 (p :: q :: l) :=
      hcs.frame (by rw [hlen]; decide) fun x _ h2 => hm x (by simp; rw [hlen] at h2; omega)
    obtain ⟨v, st2, vp, vcs, fv⟩ := sUpdate_loop hc l up u10 u11 (by decide) (by rw [hll]; decide) ucs
    rw [hll] at st2 fv
    have st3 := pblk bSBackE hc (by decide) vp trivial
    let w := bSBackE.res.toState v
    have fw : PFr [] [] v w := pfrR rfl rfl _
    have hlen' : (updateP (p :: q :: l)).length = 126 := (updateP_length _).trans hlen
    have wcs : Cells w 0x40000 (updateP (p :: q :: l)) :=
      vcs.frame (by rw [hlen']; decide) fun x _ _ => fw.2 x (by simp)
    obtain ⟨t, st4, tp, tnd, ft⟩ := sEmit_loop hc n (s := w) (a := a + 16) rfl
      ((fw.1 .x11 (by decide)).trans ((fv.1 .x11 (by decide)).trans ((ru .x11 (by decide)).trans h11)))
      ((fw.1 .x12 (by decide)).trans ((fv.1 .x12 (by decide)).trans u12))
      ((fw.1 .x13 (by decide)).trans ((fv.1 .x13 (by decide)).trans u13))
      (by omega) (by omega) (by omega) hlen' wcs
    have hst := ((st1.trans st2).trans st3).trans st4
    change Steps im s (7 + 25 * (124 + 1) + 1 + (7 + 3133 * n)) (7 + 25 * (124 + 1) + 1 + (7 + 3133 * n)) t at hst
    rw [show 7 + 25 * (124 + 1) + 1 + (7 + 3133 * n) = 7 + 3133 * (n + 1) by omega] at hst
    have f1 : PFr callerClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] s u :=
      PFr.weaken ⟨ru, hm⟩ (by decide) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * (n + 1 + 1)), by simp, le_rfl, by omega⟩)
    have f2 : PFr callerClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] u v :=
      fv.weaken (by decide) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(0x40000, 0x407e0), by simp, le_rfl, by decide⟩)
    have f3 : PFr callerClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] v w :=
      fw.weaken (by decide) (by simp [PSub])
    have f4 : PFr callerClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] w t :=
      ft.weaken (fun _ h => h) (by
        intro r hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact ⟨(0x40000, 0x407e0), by simp, le_rfl, le_rfl⟩
        · exact ⟨(a, a + 16 * (n + 1 + 1)), by simp, by omega, by omega⟩)
    have fuvt := (f2.trans f3).trans f4
    refine ⟨t, hst, tp, ⟨?_, tnd⟩, f1.trans fuvt⟩
    have ha0 : readPair t (W a) = p := by
      unfold readPair
      rw [pmem ft.2 (by omega) (by simp; omega), pmem fw.2 (by omega) (by simp),
        pmem fv.2 (by omega) (by simp; omega), bv_ofNat_add,
        pmem ft.2 (by omega) (by simp; omega), pmem fw.2 (by omega) (by simp),
        pmem fv.2 (by omega) (by simp; omega), ← bv_ofNat_add]
      exact hr
    rw [ha0]; rfl

theorem seeds_run (hc : Pa im) {s : MachineState} {seed : BitVec 128} {pos : Nat}
    (hp : pos < 2 ^ 40) (hpc : s.pc = pcP 3) (hpos : s.getMem 0x10e0#64 = W pos) (hsk : SkSeedInMem s seed) :
    PRun im s (ftsSeedsM seed pos) (rowK 14 - 3) D_CALLS fun t seeds =>
      t.pc = pc 51 ∧ SeedsAt t seeds ∧ PFr callerClob seedR s t := by
  obtain ⟨u, st0, ust, fu⟩ := sInit_run hc hpc hpos hsk
  have hlp := PRun.seqFrom (im := im) (s := u) (f := fun i => hQuery (wireBgsPrf pos 14 0 i seed))
    (n := D_CALLS) (i0 := 0) (K := 5) (B := 1) (SPrfLoop s seed pos)
    (fun i xs v _ hi hl inv => sPrf_turn hc hp hi hl inv) ⟨ust, trivial, fu⟩
  unfold ftsSeedsM
  refine PRun.mono (K := 20 + (D_CALLS * 5 + 6420000)) (B := D_CALLS * 1 + 0)
    (PRun.steps st0 le_rfl (PRun.bind hlp (K' := 6420000) (B' := 0) ?_))
    (by unfold rowK SG_D D_CALLS; decide) (by decide) fun _ _ h => h
  rintro v xs ⟨hlen, inv⟩
  have vp := inv.st.pc; rw [if_neg (by omega)] at vp
  have st1 := pblk bSCmpStart hc (by decide) vp trivial
  let w := bSCmpStart.res.toState v
  have fw : PFr callerClob [] v w := pfrR rfl rfl _
  have hhl : (halves xs).length = 126 := by rw [halves_length, hlen]; rfl
  have hne : halves xs ≠ [] := by intro e; rw [e] at hhl; contradiction
  obtain ⟨y, kc, hkc, st2, yp, ycs, fy⟩ := sCompact_loop hc (halves xs) (s := w) (a := 0x40000) (b := 0x40000) (n := 126)
    (by rw [if_neg hne]; rfl) rfl rfl inv.st.x13 (by decide) (by decide) le_rfl (by rw [hhl]) (by decide)
    (inv.cells.frame (by rw [hhl]; decide) fun x _ _ => fw.2 x (by simp))
  have st3 := pblk bSEmitInit hc (by decide) yp trivial
  let z := bSEmitInit.res.toState y
  have fz : PFr callerClob [] y z := pfrR rfl rfl _
  obtain ⟨hcl, hcm, hco⟩ := compactP_spec xs hlen
  change Cells y 0x40000 (compactP xs) at ycs
  obtain ⟨q, st4, qp, qnd, fq⟩ := sEmit_loop hc 2047 (s := z) (a := 0x50000) (ps := compactP xs) rfl rfl rfl rfl
    (by decide) le_rfl (by decide) hcl (ycs.frame (by rw [hcl]; decide) fun x _ _ => fz.2 x (by simp))
  have st6 := pblk bExit hc (by decide) qp trivial
  let t := bExit.res.toState q
  have ft : PFr callerClob seedR q t := pfrR rfl rfl _
  rw [outputsP_eq 2048 _ hco, hcm] at qnd
  have hall : PFr callerClob seedR s t :=
    (((inv.fr.trans (fw.weaken (fun _ h => h) (by simp [PSub]))).trans
      (fy.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(0x40000, 0x60000), by simp [seedR], by decide, by decide⟩))).trans
      (fz.weaken (fun _ h => h) (by simp [PSub]))).trans
      ((fq.weaken (fun _ h => h) (by
        intro r hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl <;> exact ⟨(0x40000, 0x60000), by simp [seedR], by decide, by decide⟩)).trans ft)
  have hstep := (((st1.trans st2).trans st3).trans st4).trans st6
  change Steps im v (2 + kc + 4 + (7 + 3133 * 2047) + 1) (2 + kc + 4 + (7 + 3133 * 2047) + 1) t at hstep
  refine (PRun.steps hstep le_rfl (PRun.ret (a := seedRow 2048 (seedDiffs xs))
    ⟨by pev [t, bExit.res]; rfl, fun j hj => ?_, hall⟩)).mono (by rw [hhl] at hkc; omega) le_rfl fun _ _ h => h
  have := dNodes qnd (by rw [seedRow_length]; exact hj)
  have hq : ∀ a, t.getMem a = q.getMem a := fun a =>
    SymState.memEq_of_nil rfl q _ a
  exact ⟨⟨(hq _).trans this.1.1, (hq _).trans this.1.2⟩, this.2⟩

end Seeds


section MergeArith

structure Trio where
  l : Word
  m : Word
  h : Word

def valT (x : Trio) : Nat := x.l.toNat + 2 ^ 64 * x.m.toNat + 2 ^ 128 * x.h.toNat
def limbs (n : Node) : Trio := ⟨nodeLo0 n, nodeLo1 n, BitVec.ofNat 64 (nodeHiBit n)⟩

theorem val_limbs (n : Node) : valT (limbs n) = n.toNat := by
  have hn := n.isLt
  have hi : nodeHiBit n = n.toNat / 2 ^ 128 := by
    rw [nodeHiBit, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega
  simp only [valT, limbs, nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, hi]
  omega

theorem val_inj (x y : Trio) (h : valT x = valT y) : x = y := by
  cases x with | mk a b c =>
    cases y with | mk d e f =>
      simp only [valT] at h
      have := a.isLt; have := b.isLt; have := d.isLt; have := e.isLt
      congr 1 <;> apply BitVec.eq_of_toNat_eq <;> omega

theorem catT (x y : Word) (k : Nat) (hk : k ≤ 64) (hx : x.toNat < 2 ^ k) :
    (x ||| y <<< k).toNat = x.toNat + y.toNat % 2 ^ (64 - k) * 2 ^ k := by
  have e : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e, Nat.mul_mod_mul_right,
    ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift hx, Nat.shiftLeft_eq]

def rem135 (x : Word) : Word := rv64_remu x 135#64
def quo135 (x : Word) : Word := rv64_divu x 135#64
theorem rem135N (x : Word) : (rem135 x).toNat = x.toNat % 135 := rv64_remu_toNat x _ (by decide)
theorem quo135N (x : Word) : (quo135 x).toNat = x.toNat / 135 := rv64_divu_toNat x _ (by decide)

def finishT (x y r : Word) : Trio :=
  ⟨x, ((y <<< 7) >>> 7) ||| (r <<< 57), r >>> 7⟩

theorem finishT_val (x y r : Word) :
    valT (finishT x y r) = x.toNat + 2 ^ 64 * (y.toNat % 2 ^ 57) + r.toNat * 2 ^ 121 := by
  have ey := bv_shl_shr_toNat y 7 (by decide)
  simp only [valT, finishT]
  rw [catT _ _ _ (by decide) (by omega), ey, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

def wordAt (a : BitVec 256) (k : Nat) : Word := a.extractLsb' k 64

theorem chain_limbs (a : BitVec 256) :
    finishT (wordAt a 0) (wordAt a 64) (rem135 (wordAt a 128)) = limbs (chainNodeOf a) := by
  apply val_inj
  have ha := a.isLt
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 135 < 135 := Nat.mod_lt _ (by decide)
  rw [finishT_val, rem135N, val_limbs, chainNodeOf, HI_A, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : (a.extractLsb' 0 121).toNat + (a.extractLsb' 128 64).toNat % 135 * 2 ^ 121 < 2 ^ 129)]
  simp only [wordAt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  omega


def dig1 (v u : Word) : Word :=
  ((rem135 (u >>> 41) <<< 56) ||| ((u <<< 23) >>> 8)) ||| (v >>> 49)

def dig0 (d v w : Word) : Word :=
  ((rem135 d <<< 56) ||| ((v <<< 15) >>> 8)) ||| (w >>> 57)

theorem dig1_val (v u : Word) :
    (dig1 v u).toNat = (u.toNat / 2 ^ 41 % 135) * 2 ^ 56 + (u.toNat % 2 ^ 41) * 2 ^ 15 + v.toNat / 2 ^ 49 := by
  have eu := u.isLt; have ev := v.isLt
  have mid : (u <<< 23) >>> 8 = ((u <<< 23) >>> 23) <<< 15 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [dig1, mid, BitVec.or_assoc, BitVec.or_comm (((u <<< 23) >>> 23) <<< 15), BitVec.or_comm]
  have s0 : (v >>> 49).toNat < 2 ^ 15 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have e := catT (v >>> 49) ((u <<< 23) >>> 23) 15 (by decide) s0
  rw [bv_shl_shr_toNat _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
  rw [catT _ _ _ (by decide) (by omega), e, rem135N, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem dig0_val (d v w : Word) :
    (dig0 d v w).toNat = (d.toNat % 135) * 2 ^ 56 + (v.toNat % 2 ^ 49) * 2 ^ 7 + w.toNat / 2 ^ 57 := by
  have ev := v.isLt; have ew := w.isLt
  have mid : (v <<< 15) >>> 8 = ((v <<< 15) >>> 15) <<< 7 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [dig0, mid, BitVec.or_assoc, BitVec.or_comm (((v <<< 15) >>> 15) <<< 7), BitVec.or_comm]
  have s0 : (w >>> 57).toNat < 2 ^ 7 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have e := catT (w >>> 57) ((v <<< 15) >>> 15) 7 (by decide) s0
  rw [bv_shl_shr_toNat _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
  rw [catT _ _ _ (by decide) (by omega), e, rem135N]
  omega

def red56X (x w v u : Word) : Trio := finishT x w (rem135 (dig0 (dig1 v u) v w))

def red56Q (w v u : Word) : Pair :=
  let d1 := dig1 v u
  let q2 := quo135 (u >>> 41)
  let q1 := quo135 d1
  let q0 := quo135 (dig0 d1 v w)
  (q0 ||| (q1 <<< 56), (q1 >>> 8) ||| (q2 <<< 48))

theorem red56_split (x w v u : Word) :
    let z := x.toNat + 2 ^ 64 * w.toNat + 2 ^ 128 * v.toNat + 2 ^ 192 * u.toNat
    valT (red56X x w v u) = z % CHAIN_RADIX ∧ valP (red56Q w v u) = z / CHAIN_RADIX := by
  intro z
  have h1 := dig1_val v u
  have h0 := dig0_val (dig1 v u) v w
  have hx := x.isLt; have hw := w.isLt; have hv := v.isLt; have hu := u.isLt
  have hq0 : (quo135 (dig0 (dig1 v u) v w)).toNat < 2 ^ 56 := by rw [quo135N]; omega
  have hq1 : (quo135 (dig1 v u) >>> 8).toNat < 2 ^ 48 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, quo135N]; omega
  dsimp only [z, CHAIN_RADIX, HI_A]
  constructor
  · rw [red56X, finishT_val, rem135N]; omega
  · dsimp only [valP, red56Q]
    rw [catT _ _ _ (by decide) hq0, catT _ _ _ (by decide) hq1]
    simp only [quo135N, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

def rx56 (a : BitVec 256) : Trio := red56X (wordAt a 0) (wordAt a 64) (wordAt a 128) (wordAt a 192)
def rq56 (a : BitVec 256) : Pair := red56Q (wordAt a 64) (wordAt a 128) (wordAt a 192)

theorem red56_spec (a : BitVec 256) :
    rx56 a = limbs (mergeNodeOf a) ∧ valP (rq56 a) = mergeQuot a ∧ mergeQuot a < 2 ^ 128 := by
  have ha := a.isLt
  have he : (wordAt a 0).toNat + 2 ^ 64 * (wordAt a 64).toNat + 2 ^ 128 * (wordAt a 128).toNat +
      2 ^ 192 * (wordAt a 192).toNat = a.toNat := by
    simp only [wordAt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  have h := red56_split (wordAt a 0) (wordAt a 64) (wordAt a 128) (wordAt a 192)
  dsimp only at h
  rw [he] at h
  exact ⟨val_inj _ _ (by rw [val_limbs, mergeNodeOf_toNat]; exact h.1), h.2,
    by unfold mergeQuot CHAIN_RADIX HI_A; omega⟩


def carryR (x y : Word) : Word := if (x + y).ult y then 1#64 else 0#64

theorem carryR_val (x y : Word) : (x + y).toNat + 2 ^ 64 * (carryR x y).toNat = x.toNat + y.toNat := by
  have := x.isLt; have := y.isLt
  simp only [carryR, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  split <;> simp only [BitVec.reduceToNat] <;> omega

def plus2 (x : Trio) (p : Pair) : Trio :=
  let c := carryR x.l p.1
  ⟨x.l + p.1, x.m + p.2 + c, x.h + carryR x.m p.2 + carryR (x.m + p.2) c⟩

def plus3 (x y : Trio) : Trio :=
  let c := carryR x.l y.l
  ⟨x.l + y.l, x.m + y.m + c, x.h + y.h + carryR x.m y.m + carryR (x.m + y.m) c⟩

theorem plus2_val (x : Trio) (p : Pair) (h : valT x + valP p < 2 ^ 192) :
    valT (plus2 x p) = valT x + valP p := by
  have h0 := carryR_val x.l p.1
  have h1 := carryR_val x.m p.2
  have h2 := carryR_val (x.m + p.2) (carryR x.l p.1)
  have := (x.l + p.1).isLt; have := (x.m + p.2 + carryR x.l p.1).isLt
  simp only [valT, valP, plus2] at h ⊢
  rw [BitVec.toNat_add (x.h + _), BitVec.toNat_add x.h]
  omega

theorem plus3_val (x y : Trio) (h : valT x + valT y < 2 ^ 192) :
    valT (plus3 x y) = valT x + valT y := by
  have h0 := carryR_val x.l y.l
  have h1 := carryR_val x.m y.m
  have h2 := carryR_val (x.m + y.m) (carryR x.l y.l)
  have := (x.l + y.l).isLt; have := (x.m + y.m + carryR x.l y.l).isLt
  simp only [valT, plus3] at h ⊢
  rw [BitVec.toNat_add (x.h + y.h + _), BitVec.toNat_add (x.h + y.h), BitVec.toNat_add x.h]
  omega

def scaledT (x k : Word) (s t : Nat) : Trio :=
  let l := x * k
  let h := rv64_mulhu x k
  ⟨l <<< s, (l >>> t) ||| (h <<< s), h >>> t⟩

theorem scaledT_val (x k : Word) (s t : Nat) (hs : s + t = 64) :
    valT (scaledT x k s t) = x.toNat * k.toNat * 2 ^ s := by
  have e : (2 : Nat) ^ 64 = 2 ^ s * 2 ^ t := by rw [← pow_add, hs]
  have lt : ((x * k) >>> t).toNat < 2 ^ s := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← e]
    exact (x * k).isLt
  simp only [scaledT, valT]
  rw [catT _ _ _ (by omega) lt, show 64 - s = t by omega]
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_mul, rv64_mulhu_toNat]
  generalize x.toNat * k.toNat = p
  have sh : (p % 2 ^ 64 * 2 ^ s) % 2 ^ 64 = (p % 2 ^ 64 % 2 ^ t) * 2 ^ s := by
    conv_lhs => rhs; rw [e, Nat.mul_comm]
    rw [Nat.mul_mod_mul_right]
  rw [sh]
  have d0 := Nat.mod_add_div (p % 2 ^ 64) (2 ^ t)
  have d1 := Nat.mod_add_div (p / 2 ^ 64) (2 ^ t)
  have d2 := Nat.mod_add_div p (2 ^ 64)
  rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by rfl]
  have e128 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 64 * (2 ^ s * 2 ^ t) := congrArg (2 ^ 64 * ·) e
  calc
    _ = (p % 2 ^ 64 % 2 ^ t + 2 ^ t * (p % 2 ^ 64 / 2 ^ t) + 2 ^ 64 * (p / 2 ^ 64 % 2 ^ t + 2 ^ t * (p / 2 ^ 64 / 2 ^ t))) * 2 ^ s := by
      rw [e128, show 2 ^ 64 * (p % 2 ^ 64 / 2 ^ t + p / 2 ^ 64 % 2 ^ t * 2 ^ s) =
        2 ^ s * 2 ^ t * (p % 2 ^ 64 / 2 ^ t) + 2 ^ 64 * (p / 2 ^ 64 % 2 ^ t * 2 ^ s) by rw [← e, Nat.mul_add]]
      ring
    _ = _ := by rw [d0, d1, d2]

def offsetT (k : Nat) (q : Pair) : Trio :=
  if k = 1 then scaledT q.2 18225#64 50 14 else scaledT q.1 135#64 57 7

theorem offsetT_val (k : Nat) (q : Pair) :
    valT (offsetT k q) = smA k (valP q) ∧ valT (offsetT k q) < 2 ^ 130 := by
  have hl := q.1.isLt; have hm := q.2.isLt
  unfold offsetT
  split
  · subst k
    rw [scaledT_val _ _ _ _ (by decide)]
    simp only [smA, smA1, SM_S1, SM_B, valP, BitVec.reduceToNat]; omega
  · rename_i h
    rw [scaledT_val _ _ _ _ (by decide), show smA k = smA0 by unfold smA; split <;> first | contradiction | rfl]
    simp only [smA0, SM_S0, SM_B, valP, BitVec.reduceToNat]; omega

def reduceT (x : Trio) : Trio := finishT x.l x.m (rem135 ((x.h <<< 7) ||| (x.m >>> 57)))

theorem reduceT_val (x : Trio) (h : valT x < 2 ^ 185) :
    valT (reduceT x) = valT x % CHAIN_RADIX := by
  have := x.l.isLt; have := x.m.isLt
  have hm : (x.m >>> 57).toNat < 2 ^ 7 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  rw [reduceT, finishT_val, rem135N, BitVec.or_comm, catT _ _ _ (by decide) hm,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [valT, CHAIN_RADIX, HI_A] at h ⊢
  rw [Nat.mod_eq_of_lt (by omega : x.h.toNat < 2 ^ (64 - 7))]
  omega

def synT (k : Nat) (a b : BitVec 256) : Trio :=
  reduceT (plus3 (plus3 (plus2 (offsetT k (rq56 a)) (rq56 b)) (rx56 b)) (rx56 a))

theorem synT_eq (k : Nat) (a b : BitVec 256) :
    synT k a b = limbs (smSyn (smA k) a b) := by
  obtain ⟨ha, qa, _⟩ := red56_spec a
  obtain ⟨hb, qb, lb⟩ := red56_spec b
  obtain ⟨hg, lg⟩ := offsetT_val k (rq56 a)
  have va : valT (rx56 a) = a.toNat % CHAIN_RADIX := by rw [ha, val_limbs, mergeNodeOf_toNat]
  have vb : valT (rx56 b) = b.toNat % CHAIN_RADIX := by rw [hb, val_limbs, mergeNodeOf_toNat]
  have ma : valT (rx56 a) < 2 ^ 129 := by rw [ha, val_limbs]; exact (mergeNodeOf a).isLt
  have mb : valT (rx56 b) < 2 ^ 129 := by rw [hb, val_limbs]; exact (mergeNodeOf b).isLt
  have e1 := plus2_val (offsetT k (rq56 a)) (rq56 b) (by omega)
  have e2 := plus3_val (plus2 (offsetT k (rq56 a)) (rq56 b)) (rx56 b) (by omega)
  have e3 := plus3_val (plus3 (plus2 (offsetT k (rq56 a)) (rq56 b)) (rx56 b)) (rx56 a) (by omega)
  apply val_inj
  rw [synT, reduceT_val _ (by omega), e3, e2, e1, hg, qa, qb, va, vb, val_limbs, smSyn_toNat]
  congr 1; omega

end MergeArith


section LCall

pblock bLCall 383 11
-- Yukon R-h: word 404 jumps to the shared merge at 0x5df0.
pblock bLHop 394 1

abbrev lcallClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

theorem lcall_run (hc : Pa im) {s : MachineState} {R : Word} {src g r lf pos ow : Nat} {tp : Node × Node}
    (hpc : s.pc = pcP 383) (hR : s.getReg .x1 &&& ~~~1#64 = R)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000) (h8 : s.getReg .x8 = W src)
    (h20 : s.getReg .x20 = W g) (hg : g < 1024)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r lf 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 pos 0 ow)) :
    PRun im s (hQuery (wireBgsMerge pos r ow lf tp.1 tp.2)) 32 1 fun t ans =>
      t.pc = R ∧ HoutAt t ans ∧ PFr lcallClob [(0x1000, 0x1060)] s t := by
  have hmod : (W g &&& 511#64) = W (g % 512) := pand 9 (by omega) (by decide)
  have hptr : W src + (W g &&& 511#64) <<< 6 = W (src + 64 * (g % 512)) := by
    rw [hmod, pshl, bv_ofNat_add]; congr 1; omega
  have hlt : g % 512 < 512 := Nat.mod_lt _ (by decide)
  have hroom : src + 64 * (g % 512) + 56 ≤ 0x1000000 := by omega
  have st1 := pblk bLCall hc (by decide) hpc (by
    pev [bLCall.res, h8, h20, hptr, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega),
      pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  have st2 := pblk bLHop hc (by decide) (s := bLCall.res.toState s) rfl trivial
  have st1 := st1.trans st2
  let u := bLHop.res.toState (bLCall.res.toState s)
  have r1 : RegsPreserved lcallClob s (bLCall.res.toState s) := SymState.regsPreserved rfl s _
  have r2 : RegsPreserved [] (bLCall.res.toState s) u := SymState.regsPreserved rfl _ _
  have ru : RegsPreserved lcallClob s u := fun r hr => (r2 r (by simp)).trans (r1 r hr)
  have mu : ∀ a, u.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl _ _ a).trans (SymState.memEq_of_nil rfl s _ a)
  have hcode : CodeAt im 0x2460 CODE_hash_merge_m := hc.2.1
  have hhm := ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs.hashMergeM_spec hcode u rfl KIND_BGS_LEAF r (bgsWord1 pos 0 ow) lf 0 tp.1 tp.2
    (by pev [u, bLHop.res, bLCall.res, h28]) (by pev [u, bLHop.res, bLCall.res, h29])
    (by pev [u, bLHop.res, bLCall.res, h8, h20, hptr]; exact ht1.1)
    (by pev [u, bLHop.res, bLCall.res, h8, h20, hptr, bv_ofNat_add]; exact ht1.2.1)
    (by pev [u, bLHop.res, bLCall.res, h8, h20, hptr, bv_ofNat_add]; exact ht1.2.2)
    (by pev [u, bLHop.res, bLCall.res, h8, h20, hptr, bv_ofNat_add]; exact ht2.1)
    (by pev [u, bLHop.res, bLCall.res, h8, h20, hptr, bv_ofNat_add]; rw [show src + 64 * (g % 512) + 40 = src + 64 * (g % 512) + 32 + 8 by omega]; exact ht2.2.1)
    (by pev [u, bLHop.res, bLCall.res, h8, h20, hptr, bv_ofNat_add]; rw [show src + 64 * (g % 512) + 48 = src + 64 * (g % 512) + 32 + 16 by omega]; exact ht2.2.2)
  have hhm' : PRun im u (hQuery (wireBgsMerge pos r ow lf tp.1 tp.2)) 20 1 fun t ans =>
      t.pc = R ∧ HoutAt t ans ∧ PFr lcallClob [(0x1000, 0x1060)] s t := by
    refine hhm.conseq le_rfl ?_
    rintro t ans c ⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩ _
    refine ⟨⟨h1.trans (by rw [ru .x1 (by decide), hR]), fun i hi => ?_,
      ru.trans h6 (fun _ h => h) (by decide), fun a ha => (h7 a ha).trans (mu a)⟩,
      by simp only [Cost]; omega, le_rfl⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [h2, h3, h4, h5]
  exact PRun.steps st1 le_rfl hhm'

end LCall


section RowPass

pblock bRMask0 84 11
pblock bRMask1 95 2
pblock bRMask1Set 97 2
pblock bRMask2 99 2
pblock bRMask2Set 101 1
pblock bRMaskEnd 102 4

pblock bGrp0 106 2
pblock bGrpMid 108 5
pblock bGrpR1 113 8
pblock bGrpC 121 23

pblock bMPrep 144 4
pblock bMLCall 148 1
pblock bMLRed 149 33
pblock bMLQuot 182 14

-- Yukon MA: three call sites (words 196..218) and the exit jump (219) of the shared mul-add-reduce body.
pblock bSite0 196 8
pblock bSite1 204 8
pblock bSite2 212 7
pblock bSiteX 219 1
-- Yukon MA: the shared body, words 250..291 (`jal` to 404) and 404..421 (`jalr x0,0(x1)`).
pblock bBodyA 250 13
pblock bBodyB 263 4
pblock bBodyC 267 4
pblock bBodyCJ 271 1
pblock bAdd9 272 10
pblock bAdd8 273 9
pblock bBodyE 395 14

pblock bRLCall 369 1
pblock bRLC1 370 2
pblock bRLPost 372 7

pblock bGNext 379 2
pblock bGExit 381 2

abbrev rowR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000, 0xf0000), (0x40000, 0x60000)]

def rowMaskExpr (r : Nat) : Word :=
  ((0xffffffffffff3f17#64 >>> (((W r + 18446744073709551614#64 &&& 3#64) <<< 3).toNat % 64)) &&& 255#64)

theorem rowMask_val : ∀ r < 14, 1 ≤ r →
    rowMaskExpr r = W ((smMasks 16).getD r 0) ∧
    (r ≠ 1 → r ≠ 2 → (smMasks 32).getD r 0 = (smMasks 16).getD r 0 ∧
      (smMasks 64).getD r 0 = (smMasks 16).getD r 0) := by
  decide +kernel

theorem smMasks_lt : ∀ U ∈ ([16, 32, 64] : List Nat), ∀ r < 14, (smMasks U).getD r 0 < 256 := by
  decide +kernel

theorem smGroups_shift {p : HTPos} {r : Nat} (h1 : 1 ≤ r) (h2 : r < 14) :
    (W (nOwners p.U r) <<< ((if (W r + 18446744073709551615#64).ult 1#64 then (1 : Word) else 0).toNat % 64)) =
      W (smGroups p.U r) := by
  have hu : p.U = 16 ∨ p.U = 32 ∨ p.U = 64 := by
    unfold HTPos.U; rcases uLog_mem p with h | h | h <;> rw [h] <;> decide
  rcases hu with h | h | h <;> rw [h] <;> (clear * - h1 h2; revert r; decide +kernel)

theorem rowInit_run (hc : Pa im) {s : MachineState} {gd : Item} {r : Nat}
    (h1 : 1 ≤ r) (h2 : r < 14) (hpc : s.pc = pcP 84)
    (h21 : s.getReg .x21 = W (nOwners gd.pos.U r)) (h22 : s.getReg .x22 = W r)
    (hul : s.getMem 0x1118#64 = W gd.pos.uLog) :
    ∃ u k, k ≤ 21 ∧ Steps im s k k u ∧ u.pc = pcP 106 ∧
      u.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) ∧
      u.getReg .x3 = W (smGroups gd.pos.U r) ∧
      u.getReg .x31 = 0xb0000#64 ∧
      PFr [.x3, .x4, .x5, .x6, .x7, .x31] [] s u := by
  have st0 := pblk bRMask0 hc (by decide) hpc (by pev [bRMask0.res])
  let u0 := bRMask0.res.toState s
  have f0 : PFr [.x4, .x5, .x6, .x7] [] s u0 := pfrR rfl rfl _
  have hm16 := (rowMask_val r h2 h1).1
  have hu0_4' : u0.getReg .x4 = W ((smMasks 16).getD r 0) := by
    pev [u0, bRMask0.res, h22]; exact hm16
  have hu0_21 : u0.getReg .x21 = W (nOwners gd.pos.U r) := (f0.1 .x21 (by decide)).trans h21
  have hu0_22 : u0.getReg .x22 = W r := (f0.1 .x22 (by decide)).trans h22
  have hfinish : ∀ {v : MachineState} {k0 : Nat}, k0 ≤ 17 → Steps im s k0 k0 v → v.pc = pcP 102 →
      v.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) →
      v.getReg .x21 = W (nOwners gd.pos.U r) → v.getReg .x22 = W r →
      PFr [.x4, .x5, .x6, .x7] [] s v →
      ∃ u k, k ≤ 21 ∧ Steps im s k k u ∧ u.pc = pcP 106 ∧
        u.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) ∧
        u.getReg .x3 = W (smGroups gd.pos.U r) ∧
        u.getReg .x31 = 0xb0000#64 ∧
        PFr [.x3, .x4, .x5, .x6, .x7, .x31] [] s u := by
    intro v k0 hk0 stv vp v4 v21 v22 fv
    have stE := pblk bRMaskEnd hc (by decide) vp trivial
    let u := bRMaskEnd.res.toState v
    have fE : PFr [.x3, .x5, .x31] [] v u := pfrR rfl rfl _
    refine ⟨u, k0 + 4, by omega, stv.trans stE, rfl, (fE.1 .x4 (by decide)).trans v4, ?_, rfl,
      (fv.weaken (by decide) (by simp [PSub])).trans (fE.weaken (by decide) (by simp [PSub]))⟩
    pev [u, bRMaskEnd.res, v21, v22]
    exact smGroups_shift h1 h2
  have hp0 : u0.pc = if gd.pos.uLog = 4 then pcP 102 else pcP 95 := by
    pev [u0, bRMask0.res, hul]
    rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> rfl
  rcases uLog_mem gd.pos with hU | hU
  · rw [if_pos hU] at hp0
    have hUeq : gd.pos.U = 16 := by unfold HTPos.U; rw [hU]; rfl
    exact hfinish (by decide) st0 hp0 (by rw [hUeq]; exact hu0_4') hu0_21 hu0_22 f0
  · have hne4 : gd.pos.uLog ≠ 4 := by rcases hU with h | h <;> omega
    rw [if_neg hne4] at hp0
    have hUeq : gd.pos.U = 32 ∨ gd.pos.U = 64 := by unfold HTPos.U; rcases hU with h | h <;> rw [h] <;> decide
    have st1 := pblk bRMask1 hc (by decide) hp0 trivial
    let u1 := bRMask1.res.toState u0
    have f1 : PFr [.x4, .x5, .x6, .x7] [] s u1 := f0.trans (pfrR rfl rfl _)
    have hp1 : u1.pc = if r = 1 then pcP 97 else pcP 99 := by
      pev [u1, bRMask1.res, hu0_22]
      clear * - h1 h2; revert r; decide +kernel
    by_cases hr1 : r = 1
    · rw [if_pos hr1] at hp1
      have st2 := pblk bRMask1Set hc (by decide) hp1 trivial
      let u2 := bRMask1Set.res.toState u1
      have f2 : PFr [.x4, .x5, .x6, .x7] [] s u2 := f1.trans (pfrR rfl rfl _)
      refine hfinish (by decide) ((st0.trans st1).trans st2) rfl ?_ ((f2.1 .x21 (by decide)).trans h21)
        ((f2.1 .x22 (by decide)).trans h22) f2
      subst r; rcases hUeq with h | h <;> rw [h] <;> rfl
    · rw [if_neg hr1] at hp1
      have st2 := pblk bRMask2 hc (by decide) hp1 trivial
      let u2 := bRMask2.res.toState u1
      have f2 : PFr [.x4, .x5, .x6, .x7] [] s u2 := f1.trans (pfrR rfl rfl _)
      have hp2 : u2.pc = if r = 2 then pcP 101 else pcP 102 := by
        pev [u2, bRMask2.res, (f1.1 .x22 (by decide)).trans h22]
        clear * - h1 h2; revert r; decide +kernel
      by_cases hr2 : r = 2
      · rw [if_pos hr2] at hp2
        have st3 := pblk bRMask2Set hc (by decide) hp2 trivial
        let u3 := bRMask2Set.res.toState u2
        have f3 : PFr [.x4, .x5, .x6, .x7] [] s u3 := f2.trans (pfrR rfl rfl _)
        refine hfinish (by decide) (((st0.trans st1).trans st2).trans st3) rfl ?_
          ((f3.1 .x21 (by decide)).trans h21) ((f3.1 .x22 (by decide)).trans h22) f3
        subst r; rcases hUeq with h | h <;> rw [h] <;> rfl
      · rw [if_neg hr2] at hp2
        refine hfinish (by decide) ((st0.trans st1).trans st2) hp2 ?_
          ((f2.1 .x21 (by decide)).trans h21) ((f2.1 .x22 (by decide)).trans h22) f2
        have hsame := (rowMask_val r h2 h1).2 hr1 hr2
        have hu2_4 : u2.getReg .x4 = W ((smMasks 16).getD r 0) := by
          have : u2.getReg .x4 = u0.getReg .x4 :=
            (SymState.regsPreserved (clob := [.x5]) rfl u1 _ .x4 (by decide)).trans
              (SymState.regsPreserved (clob := [.x5]) rfl u0 _ .x4 (by decide))
          exact this.trans hu0_4'
        rcases hUeq with h | h <;> rw [h, hu2_4]
        · rw [hsame.1]
        · rw [hsame.2]

theorem owner_stride {U r g j : Nat} (_h1 : 1 ≤ r) (_h2 : r < 14) (hg : g < smGroups U r) (hU : U = 16 ∨ U = 32 ∨ U = 64)
    (hj : j < 8) :
    smOwnerAt r g j = smOwnerAt r g 0 + j * (if r = 1 then 32 else 64) ∧ smOwnerAt r g j < 512 := by
  have hsg : smGroups U r ≤ if r = 1 then 1024 else 512 := by
    unfold smGroups nOwners; rcases hU with rfl | rfl | rfl <;> split_ifs <;> omega
  unfold smOwnerAt smOwner
  split_ifs at * <;> omega

theorem bgsWord1_step {pos r g j : Nat} {U : Nat} (hp : pos < 2 ^ 40) (h1 : 1 ≤ r) (h2 : r < 14)
    (hU : U = 16 ∨ U = 32 ∨ U = 64) (hg : g < smGroups U r) (hj : j < 7) :
    W (bgsWord1 pos 0 (smOwnerAt r g j)) + W ((if r = 1 then 32 else 64) * 2 ^ 48) =
      W (bgsWord1 pos 0 (smOwnerAt r g (j + 1))) := by
  have ⟨a0, b0⟩ := owner_stride h1 h2 hg hU (show j < 8 by omega)
  have ⟨a1, b1⟩ := owner_stride h1 h2 hg hU (show j + 1 < 8 by omega)
  rw [bv_ofNat_add]; apply congrArg W
  simp only [bgsWord1, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt (show smOwnerAt r g j < 2 ^ 16 by omega),
    Nat.mod_eq_of_lt (show smOwnerAt r g (j + 1) < 2 ^ 16 by omega)]
  rw [a0, a1]; split_ifs <;> omega

theorem bgsWord1_plus3 {pos r g : Nat} {U : Nat} (hp : pos < 2 ^ 40) (h1 : 1 ≤ r) (h2 : r < 14)
    (hU : U = 16 ∨ U = 32 ∨ U = 64) (hg : g < smGroups U r) :
    let st : Word := W ((if r = 1 then 32 else 64) * 2 ^ 48)
    W (bgsWord1 pos 0 (smOwnerAt r g 0)) + ((st <<< 1) + st) = W (bgsWord1 pos 0 (smOwnerAt r g 3)) := by
  have h01 := bgsWord1_step hp h1 h2 hU hg (j := 0) (by decide)
  have h12 := bgsWord1_step hp h1 h2 hU hg (j := 1) (by decide)
  have h23 := bgsWord1_step hp h1 h2 hU hg (j := 2) (by decide)
  dsimp only
  have hsh : (W ((if r = 1 then 32 else 64) * 2 ^ 48) <<< 1) =
      W ((if r = 1 then 32 else 64) * 2 ^ 48) + W ((if r = 1 then 32 else 64) * 2 ^ 48) := by
    rw [pshl, bv_ofNat_add]; apply congrArg W; split_ifs <;> decide
  rw [hsh, ← BitVec.add_assoc, ← BitVec.add_assoc, h01, h12, h23]

theorem smClass_eval (t : Nat) (ht : t < 512) :
    (((if (W t >>> 6).ult 3#64 then (1 : Word) else 0) <<< 2) +
      ((if ((W t >>> 3) &&& 7#64).ult 3#64 then (1 : Word) else 0) <<< 1) +
      (if (W t &&& 7#64).ult 3#64 then (1 : Word) else 0)) = W (smClass t) := by
  rw [pshr 6 (by omega), pshr 3 (by omega), pand3 (by omega), pand3 (by omega),
    pult (by omega) (by decide), pult (by omega) (by decide), pult (by omega) (by decide)]
  unfold smClass
  by_cases a : t / 64 < 3 <;> by_cases b : t / 8 % 8 < 3 <;> by_cases c : t % 8 < 3 <;>
    simp [a, b, c]

theorem mask_testBit_eq {m c : Nat} (hm : m < 256) (hc : c < 8) :
    (((W m >>> (W c).toNat) &&& 1#64) == 0#64) = !m.testBit c := by
  have hdiv : m / 2 ^ c ≤ m := Nat.div_le_self _ _
  rw [bv_ofNat_toNat_of_lt (by omega), pshr c (by omega), pand1 (by omega),
    Nat.testBit_eq_decide_div_mod_eq]
  have : m / 2 ^ c % 2 = 0 ∨ m / 2 ^ c % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> decide

theorem hdr_merge_eq {r lf : Nat} (hr : r < 14) (hlf : lf < 16) :
    ((W r <<< 12) + 1024#64 ||| (W lf <<< 16)) = packHdr0 0 KIND_BGS_LEAF r lf 0 0 0 := by
  rw [pshl, pshl, bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    show lf * 2 ^ 16 = lf <<< 16 by rw [Nat.shiftLeft_eq],
    nat_lor_eq_add_of_shift (by omega : r * 2 ^ 12 + 1024 < 2 ^ 16)]
  simp only [packHdr0, KIND_BGS_LEAF, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : r % 16 = r := Nat.mod_eq_of_lt (by omega)
  have : lf % 4096 = lf := Nat.mod_eq_of_lt (by omega)
  rw [‹r % 16 = r›, ‹lf % 4096 = lf›]
  omega

theorem word1_or_eq {pos ow : Nat} (hp : pos < 2 ^ 40) (how : ow < 512) :
    (W pos ||| (W ow <<< 48)) = W (bgsWord1 pos 0 ow) := by
  rw [pshl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    show ow * 2 ^ 48 = ow <<< 48 by rw [Nat.shiftLeft_eq],
    nat_lor_eq_add_of_shift (by omega : pos < 2 ^ 48)]
  simp only [bgsWord1, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt (show ow < 2 ^ 16 by omega)]
  omega

theorem groupHead_run (hc : Pa im) {s : MachineState} {gd : Item} {r g : Nat}
    (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hpc : s.pc = pcP 106) (h4 : s.getReg .x4 = W ((smMasks gd.pos.U).getD r 0))
    (h20 : s.getReg .x20 = W g) (h22 : s.getReg .x22 = W r)
    (hpos : s.getMem 0x10e0#64 = W gd.pos.nat) :
    ∃ u k, k ≤ 33 ∧ Steps im s k k u ∧
      u.pc = (if smMaskedAt gd.pos.U r (g % 512) then pcP 144 else pcP 369) ∧
      u.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0 ∧
      u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)) ∧
      u.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) ∧
      PFr [.x5, .x6, .x7, .x28, .x29, .x30] [] s u := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega)
  have hhp := htPos_lt gd.pos
  have hst0 := pblk bGrp0 hc (by decide) hpc trivial
  let u0 := bGrp0.res.toState s
  have f0 : PFr [.x5] [] s u0 := pfrR rfl rfl _
  have hp0 : u0.pc = if r = 1 then pcP 113 else pcP 108 := by
    pev [u0, bGrp0.res, h22]; clear * - h1 h2; revert r; decide +kernel
  have hfinish : ∀ {v : MachineState} {k0 : Nat}, k0 ≤ 10 → Steps im s k0 k0 v → v.pc = pcP 121 →
      v.getReg .x6 = W (g % 2 ^ roundL r) → v.getReg .x7 = W (smOwnerAt r g 0) →
      v.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) →
      PFr [.x5, .x6, .x7, .x30] [] s v →
      ∃ u k, k ≤ 33 ∧ Steps im s k k u ∧
        u.pc = (if smMaskedAt gd.pos.U r (g % 512) then pcP 144 else pcP 369) ∧
        u.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0 ∧
        u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)) ∧
        u.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) ∧
        PFr [.x5, .x6, .x7, .x28, .x29, .x30] [] s u := by
    intro v k0 hk0 stv vp v6 v7 v30 fv
    have stC := pblk bGrpC hc (by decide) vp (by pev [bGrpC.res])
    let u := bGrpC.res.toState v
    have fC : PFr [.x5, .x6, .x7, .x28, .x29] [] v u := pfrR rfl rfl _
    have v4 : v.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) := (fv.1 .x4 (by decide)).trans h4
    have v20 : v.getReg .x20 = W g := (fv.1 .x20 (by decide)).trans h20
    have v22 : v.getReg .x22 = W r := (fv.1 .x22 (by decide)).trans h22
    have vpos : v.getMem 0x10e0#64 = W gd.pos.nat := (fv.2 0x10e0#64 (by simp)).trans hpos
    have hlf : g % 2 ^ roundL r < 16 := by
      have : 2 ^ roundL r ≤ 16 := by unfold roundL; split_ifs <;> decide
      exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) this
    have how : smOwnerAt r g 0 < 512 := (owner_stride h1 h2 hg hU (by decide)).2
    have hmlt : (smMasks gd.pos.U).getD r 0 < 256 := by
      rcases hU with h | h | h <;> rw [h] <;> exact smMasks_lt _ (by simp) r h2
    have hclt : smClass (g % 512) < 8 := by unfold smClass; split_ifs <;> omega
    refine ⟨u, k0 + 23, by omega, stv.trans stC, ?_, ?_, ?_, (fC.1 .x30 (by decide)).trans v30,
      (fv.weaken (by decide) (by simp [PSub])).trans (fC.weaken (by decide) (by simp [PSub]))⟩
    · have h512 : W g &&& 511#64 = W (g % 512) := pand 9 (by omega) (by decide)
      have hcls := smClass_eval (g % 512) (Nat.mod_lt _ (by decide))
      pev [u, bGrpC.res, v4, v20, h512]
      rw [hcls, show (W (smClass (g % 512))).toNat % 64 = (W (smClass (g % 512))).toNat by
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega, mask_testBit_eq hmlt hclt]
      unfold smMaskedAt
      cases ((smMasks gd.pos.U).getD r 0).testBit (smClass (g % 512)) <;> rfl
    · pev [u, bGrpC.res, v6, v22]
      exact hdr_merge_eq h2 hlf
    · pev [u, bGrpC.res, v7, vpos]
      exact word1_or_eq hhp how
  by_cases hr1 : r = 1
  · rw [if_pos hr1] at hp0
    have st1 := pblk bGrpR1 hc (by decide) hp0 trivial
    let v := bGrpR1.res.toState u0
    have fv : PFr [.x5, .x6, .x7, .x30] [] s v :=
      (f0.weaken (by decide) (by simp [PSub])).trans (pfrR rfl rfl _)
    have u0_20 : u0.getReg .x20 = W g := (f0.1 .x20 (by decide)).trans h20
    refine hfinish (by decide) (hst0.trans st1) rfl ?_ ?_ ?_ fv
    · subst r; pev [v, bGrpR1.res, u0_20]; exact pand4 (by omega)
    · subst r; pev [v, bGrpR1.res, u0_20]
      rw [pand9 (by omega), pshr 4 (by omega), pshr 9 (by omega), pshl, bv_ofNat_add]
      unfold smOwnerAt; simp only [ite_true, Nat.mul_zero, Nat.add_zero]
      apply congrArg W; omega
    · subst r; rfl
  · rw [if_neg hr1] at hp0
    have st1 := pblk bGrpMid hc (by decide) hp0 trivial
    let v := bGrpMid.res.toState u0
    have fv : PFr [.x5, .x6, .x7, .x30] [] s v :=
      (f0.weaken (by decide) (by simp [PSub])).trans (pfrR rfl rfl _)
    have u0_20 : u0.getReg .x20 = W g := (f0.1 .x20 (by decide)).trans h20
    have hrl : roundL r = 3 := by unfold roundL; split_ifs <;> omega
    refine hfinish (by decide) (hst0.trans st1) rfl ?_ ?_ ?_ fv
    · pev [v, bGrpMid.res, u0_20]; rw [hrl]; exact pand3 (by omega)
    · pev [v, bGrpMid.res, u0_20]; rw [pshr 3 (by omega)]
      unfold smOwnerAt smOwner; simp [hr1]
    · simp only [if_neg hr1]; rfl


abbrev laneClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x29, .x31]

theorem rlane_body (hc : Pa im) {s : MachineState} {ans : BitVec 256} {pos r g j U : Nat}
    (hp : pos < 2 ^ 40) (h1 : 1 ≤ r) (h2 : r < 14) (hU : U = 16 ∨ U = 32 ∨ U = 64)
    (hg : g < smGroups U r) (hj : j < 8) (hpc : s.pc = pcP 370)
    (hout : HoutAt s ans) (h29 : s.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g + 32 * j)) :
    ∃ t, Steps im s 21 24 t ∧
      t.pc = (if j + 1 < 8 then pcP 369 else pcP 379) ∧
      (j + 1 < 8 → t.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g (j + 1)))) ∧
      t.getReg .x31 = W (0xb0000 + 256 * g + 32 * (j + 1)) ∧
      PNd t (0xb0000 + 256 * g + 32 * j) (chainNodeOf ans) ∧
      PFr laneClob [(0xb0000 + 256 * g + 32 * j, 0xb0000 + 256 * g + 32 * j + 24)] s t := by
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with rfl | rfl | rfl <;> split_ifs <;> omega)
  have haddr : 0xb0000 + 256 * g + 32 * j + 24 ≤ 0xf0000 := by omega
  have st1 := pblk bRLC1 hc (by decide) hpc trivial
  let u1 := bRLC1.res.toState s
  have f1 : PFr [.x1, .x13] [] s u1 := pfrR rfl rfl _
  have m1 : ∀ x, u1.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  obtain ⟨u2, st2, p2, n10, n11, n12, r2, m2⟩ :=
    houtNodeChain_spec hc.2.2 u1 rfl ans
      (by pev [u1, bRLC1.res])
      ((m1 _).trans (hout 0 (by decide))) ((m1 _).trans (hout 1 (by decide))) ((m1 _).trans (hout 2 (by decide)))
  have p2' : u2.pc = pcP 372 := p2.trans (by pev [u1, bRLC1.res]; decide)
  have u2_29 : u2.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)) :=
    (r2 .x29 (by decide)).trans ((f1.1 .x29 (by decide)).trans h29)
  have u2_30 : u2.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) :=
    (r2 .x30 (by decide)).trans ((f1.1 .x30 (by decide)).trans h30)
  have u2_31 : u2.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) :=
    (r2 .x31 (by decide)).trans ((f1.1 .x31 (by decide)).trans h31)
  have st3 := pblk bRLPost hc (by decide) p2' (by
    pev [bRLPost.res, u2_31, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let t := bRLPost.res.toState u2
  have hm : ∀ x, t.getMem x = memEval u2 bRLPost.res.st.mem x := fun _ => rfl
  obtain ⟨nd, m3⟩ := store3 (t := t) (a := 0xb0000 + 256 * g + 32 * j) (nd := chainNodeOf ans) hm (by omega)
    (by pev [u2_31, BitVec.add_zero]) (by pev [u2_31, bv_ofNat_add]) (by pev [u2_31, bv_ofNat_add])
    (by pev [n10]) (by pev [n11]) (by pev [n12])
  have f12 : PFr laneClob [] s u2 :=
    (f1.weaken (by decide) (by simp [PSub])).trans ⟨r2.mono (by decide), fun a _ => m2 a⟩
  have f3 : PFr laneClob [(0xb0000 + 256 * g + 32 * j, 0xb0000 + 256 * g + 32 * j + 24)] u2 t :=
    ⟨(SymState.regsPreserved (clob := [.x5, .x29, .x31]) rfl u2 _).mono (by decide), m3⟩
  refine ⟨t, (st1.trans st2).trans st3, ?_, fun hlt => ?_, ?_, nd,
    (f12.weaken (fun _ h => h) (by simp [PSub])).trans f3⟩
  · pev [t, bRLPost.res, u2_31, bv_ofNat_add]
    rw [pand8 (by omega)]
    have hmod : (0xb0000 + 256 * g + 32 * j + 32) % 256 = (32 * (j + 1)) % 256 := by omega
    rw [hmod]
    interval_cases j <;> rfl
  · pev [t, bRLPost.res, u2_29, u2_30]
    exact bgsWord1_step hp h1 h2 hU hg (by omega)
  · pev [t, bRLPost.res, u2_31, bv_ofNat_add]; apply congrArg W; omega

theorem getD_push {α : Type} (as : List α) (a d : α) (j : Nat) :
    (as ++ [a]).getD j d = if j < as.length then as.getD j d else if j = as.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · simp [h2]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem rawGroup_run (hc : Pa im) {s : MachineState} {gd : Item} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 369) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) :
    let lf := g % 2 ^ roundL r
    PRun im s (seqM (fun j => chainNodeOf <$> hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2)) 8 0)
      (8 * 57) 8 fun t ns =>
        t.pc = pcP 379 ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧
        PFr laneClob [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1))] s t := by
  intro lf
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega)
  have hhp := htPos_lt gd.pos
  have hmod512 : g % 512 < 512 := Nat.mod_lt _ (by decide)
  let grR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1))]
  let Inv (j : Nat) (ns : List Node) (u : MachineState) : Prop :=
    u.pc = (if j < 8 then pcP 369 else pcP 379) ∧
    (j < 8 → u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j))) ∧
    u.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) ∧
    (∀ k < j, PNd u (0xb0000 + 256 * g + 32 * k) (ns.getD k 0)) ∧
    PFr laneClob grR s u
  have hlp := PRun.seqFrom (im := im) (s := s)
    (f := fun j => chainNodeOf <$> hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2))
    (n := 8) (i0 := 0) (K := 57) (B := 1) Inv (fun j ns u _ hj hlen hI => by
      obtain ⟨up, u29, u31, und, fu⟩ := hI
      rw [if_pos hj] at up
      have stC := pblk bRLCall hc (by decide) up trivial
      let v := bRLCall.res.toState u
      change Steps im u 1 1 v at stC
      have fv0 : PFr [.x1] [] u v := pfrR rfl rfl _
      have fv : PFr laneClob grR u v := fv0.weaken (by decide) (by simp [PSub])
      have fsv := fu.trans fv
      have vtp1 : PNd v (src + 64 * (g % 512)) tp.1 :=
        ht1.frame fsv.2 (by omega) (by intro q hq; simp only [grR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> omega)
      have vtp2 : PNd v (src + 64 * (g % 512) + 32) tp.2 :=
        ht2.frame fsv.2 (by omega) (by intro q hq; simp only [grR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> omega)
      have hlc := lcall_run hc (s := v) (R := pcP 370) rfl (by pev [v, bRLCall.res]; decide) hsrc
        ((fsv.1 .x8 (by decide)).trans h8) ((fsv.1 .x20 (by decide)).trans h20) hgB vtp1 vtp2
        ((fsv.1 .x28 (by decide)).trans h28) ((fv0.1 .x29 (by decide)).trans (u29 hj))
      have hstep := PRun.steps stC le_rfl (PRun.andThen (c := 24)
        (Q := fun t ans => Inv (j + 1) (ns ++ [chainNodeOf ans]) t) hlc fun w ans ⟨wp, wout, fw⟩ => by
        have fw' : PFr laneClob grR v w := fw.weaken (by decide) (by
          intro q hq; simp at hq; subst hq; exact ⟨(0x1000, 0x1060), by simp [grR], le_rfl, le_rfl⟩)
        have hbw29 : w.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j)) :=
          (fw.1 .x29 (by decide)).trans ((fv0.1 .x29 (by decide)).trans (u29 hj))
        have hbw30 : w.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) :=
          (fw.1 .x30 (by decide)).trans ((fsv.1 .x30 (by decide)).trans h30)
        have hbw31 : w.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) :=
          (fw.1 .x31 (by decide)).trans ((fv0.1 .x31 (by decide)).trans u31)
        obtain ⟨t, stb, tp', t29, t31, tnd, ft⟩ :=
          rlane_body hc hhp h1 h2 hU hg hj wp wout hbw29 hbw30 hbw31
        have ft' : PFr laneClob grR w t := ft.weaken (fun _ h => h) (by
          intro q hq; simp at hq; subst hq; exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [grR], by omega, by omega⟩)
        refine ⟨t, 21, by decide, stb, tp', t29, t31, fun k hk => ?_, (fsv.trans fw').trans ft'⟩
        rw [getD_push, hlen, Nat.sub_zero]
        by_cases hkj : k < j
        · rw [if_pos hkj]
          exact (((und k hkj).frame fv0.2 (by omega) (by simp)).frame fw.2 (by omega) (by simp; omega)).frame
            ft.2 (by omega) (by simp; omega)
        · have hke : k = j := by omega
          subst k; rw [if_neg (by omega), if_pos rfl]; exact tnd)
      refine (hstep.map chainNodeOf).mono (by decide) le_rfl ?_
      rintro t _ ⟨ans, hinv, rfl⟩; exact hinv)
    ⟨hpc, fun _ => h29, by simpa using h31, fun _ h => absurd h (Nat.not_lt_zero _), PFr.refl _ _ _⟩
  refine hlp.mono le_rfl le_rfl ?_
  rintro t ns ⟨_, tp', _, t31, tnd, ft⟩
  exact ⟨tp', t31, tnd, ft⟩


theorem mlane_body (hc : Pa im) {s : MachineState} {ans : BitVec 256} {pos r g j U : Nat}
    (hp : pos < 2 ^ 40) (h1 : 1 ≤ r) (h2 : r < 14) (hU : U = 16 ∨ U = 32 ∨ U = 64)
    (hg : g < smGroups U r) (hj3 : 3 ≤ j) (hj : j < 8) (hpc : s.pc = pcP 149)
    (hout : HoutAt s ans) (h29 : s.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g + 32 * j)) :
    ∃ t, Steps im s 47 65 t ∧
      t.pc = (if j + 1 < 8 then pcP 148 else pcP 196) ∧
      (j + 1 < 8 → t.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g (j + 1)))) ∧
      t.getReg .x31 = W (0xb0000 + 256 * g + 32 * (j + 1)) ∧
      PNd t (0xb0000 + 256 * g + 32 * j) (mergeNodeOf ans) ∧
      readPair t (W (0x40000 + 32 * j)) = rq56 ans ∧
      PFr laneClob [(0xb0000 + 256 * g + 32 * j, 0xb0000 + 256 * g + 32 * j + 24),
        (0x40000 + 32 * j, 0x40000 + 32 * j + 16)] s t := by
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with rfl | rfl | rfl <;> split_ifs <;> omega)
  have haddr : 0xb0000 + 256 * g + 32 * j + 24 ≤ 0xf0000 := by omega
  have st1 := pblk bMLRed hc (by decide) hpc (by
    pev [bMLRed.res, h31, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let u := bMLRed.res.toState s
  have ru : RegsPreserved lcallClob s u := SymState.regsPreserved rfl s _
  have hm1 : ∀ x, u.getMem x = memEval s bMLRed.res.st.mem x := fun _ => rfl
  have hw0 : s.getMem 0x1040#64 = wordAt ans 0 := hout 0 (by decide)
  have hw1 : s.getMem 0x1048#64 = wordAt ans 64 := hout 1 (by decide)
  have hw2 : s.getMem 0x1050#64 = wordAt ans 128 := hout 2 (by decide)
  have hw3 : s.getMem 0x1058#64 = wordAt ans 192 := hout 3 (by decide)
  have hred := (red56_spec ans).1
  obtain ⟨ndu, mu⟩ := store3 (t := u) (a := 0xb0000 + 256 * g + 32 * j) (nd := mergeNodeOf ans) hm1 (by omega)
    (by pev [h31, BitVec.add_zero]) (by pev [h31, bv_ofNat_add]) (by pev [h31, bv_ofNat_add])
    (by pev [hw0]; exact congrArg Trio.l hred)
    (by pev [hw1, hw2, hw3]; exact congrArg Trio.m hred)
    (by pev [hw1, hw2, hw3]; exact congrArg Trio.h hred)
  have u29 : u.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)) := (ru .x29 (by decide)).trans h29
  have u30 : u.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) := (ru .x30 (by decide)).trans h30
  have u31 : u.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) := (ru .x31 (by decide)).trans h31
  have hqptr : (W (0xb0000 + 256 * g + 32 * j) &&& 255#64) + 0x40000#64 = W (0x40000 + 32 * j) := by
    rw [pand8 (by omega), bv_ofNat_add]; apply congrArg W; omega
  have hqptr8 : (W (0xb0000 + 256 * g + 32 * j) &&& 255#64) + 0x40008#64 = W (0x40000 + 32 * j + 8) := by
    rw [pand8 (by omega), bv_ofNat_add]; apply congrArg W; omega
  have st2 := pblk bMLQuot hc (by decide) (s := u) rfl (by
    pev [bMLQuot.res, u31, hqptr, hqptr8, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let t := bMLQuot.res.toState u
  have rt : RegsPreserved [.x5, .x6, .x15, .x16, .x17, .x29, .x31] u t := SymState.regsPreserved rfl u _
  have hsp : storePair u t (W (0x40000 + 32 * j)) (rq56 ans) := fun x => by
    have hu15 : u.getReg .x15 = quo135 (wordAt ans 192 >>> 41) := by pev [u, bMLRed.res, hw3]; rfl
    have hu16 : u.getReg .x16 = quo135 (dig1 (wordAt ans 128) (wordAt ans 192)) := by pev [u, bMLRed.res, hw2, hw3]; rfl
    have hu17 : u.getReg .x17 = quo135 (dig0 (dig1 (wordAt ans 128) (wordAt ans 192)) (wordAt ans 128) (wordAt ans 64)) := by
      pev [u, bMLRed.res, hw1, hw2, hw3]; rfl
    simp only [t, Result.toState_getMem, bMLQuot.res, memEval, Addr.eval, E.eval, BinOp.eval, u31, hqptr, hqptr8,
      hu15, hu16, hu17, BitVec.add_zero]
    rw [show W (0x40000 + 32 * j) + 8#64 = W (0x40000 + 32 * j + 8) from bv_ofNat_add _ _]
    rfl
  obtain ⟨hrq, mt⟩ := storePair_out hsp (by omega)
  refine ⟨t, st1.trans st2, ?_, fun hlt => ?_, ?_,
    ndu.frame mt (by omega) (by simp; omega), hrq,
    ru.trans rt (by decide) (by decide), ?_⟩
  · pev [t, bMLQuot.res, u31, bv_ofNat_add]
    rw [pand8 (by omega)]
    have hmod : (0xb0000 + 256 * g + 32 * j + 32) % 256 = (32 * (j + 1)) % 256 := by omega
    rw [hmod]
    interval_cases j <;> rfl
  · pev [t, bMLQuot.res, u29, u30]
    exact bgsWord1_step hp h1 h2 hU hg (by omega)
  · pev [t, bMLQuot.res, u31, bv_ofNat_add]; apply congrArg W; omega
  · exact (MemEqOutside.mono mu fun a ha r hr => by simp at hr; subst hr; exact ha _ (by simp)).trans
      (MemEqOutside.mono mt fun a ha r hr => by simp at hr; subst hr; exact ha _ (by simp))

theorem maskedLanes_run (hc : Pa im) {s : MachineState} {gd : Item} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 144) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) :
    let lf := g % 2 ^ roundL r
    PRun im s (seqM (fun j => hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2)) 5 3)
      (4 + 5 * 98) 5 fun t hs =>
        hs.length = 5 ∧ t.pc = pcP 196 ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j, 3 ≤ j → j < 8 →
          PNd t (0xb0000 + 256 * g + 32 * j) (mergeNodeOf (hs.getD (j - 3) 0)) ∧
          readPair t (W (0x40000 + 32 * j)) = rq56 (hs.getD (j - 3) 0)) ∧
        PFr laneClob [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)] s t := by
  intro lf
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega)
  have hhp := htPos_lt gd.pos
  have hmod512 : g % 512 < 512 := Nat.mod_lt _ (by decide)
  let mgR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)]
  have stP := pblk bMPrep hc (by decide) hpc trivial
  let u0 := bMPrep.res.toState s
  have f0 : PFr laneClob mgR s u0 := (pfrR (cl := [.x5, .x29, .x31]) rfl rfl []).weaken (by decide) (by simp [PSub])
  have u0_29 : u0.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 3)) := by
    pev [u0, bMPrep.res, h29, h30]; exact bgsWord1_plus3 hhp h1 h2 hU hg
  have u0_31 : u0.getReg .x31 = W (0xb0000 + 256 * g + 32 * 3) := by
    pev [u0, bMPrep.res, h31, bv_ofNat_add]
  let Inv (j : Nat) (hs : List (BitVec 256)) (u : MachineState) : Prop :=
    u.pc = (if j < 8 then pcP 148 else pcP 196) ∧
    (j < 8 → u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j))) ∧
    u.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) ∧
    (∀ k, 3 ≤ k → k < j →
      PNd u (0xb0000 + 256 * g + 32 * k) (mergeNodeOf (hs.getD (k - 3) 0)) ∧
      readPair u (W (0x40000 + 32 * k)) = rq56 (hs.getD (k - 3) 0)) ∧
    PFr laneClob mgR s u
  have hlp := PRun.seqFrom (im := im) (s := u0)
    (f := fun j => hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2))
    (n := 5) (i0 := 3) (K := 98) (B := 1) Inv (fun j hs u hj3 hj hlen hI => by
      obtain ⟨up, u29, u31, und, fu⟩ := hI
      rw [if_pos hj] at up
      have stC := pblk bMLCall hc (by decide) up trivial
      let v := bMLCall.res.toState u
      change Steps im u 1 1 v at stC
      have fv0 : PFr [.x1] [] u v := pfrR rfl rfl _
      have fv : PFr laneClob mgR u v := fv0.weaken (by decide) (by simp [PSub])
      have fsv := fu.trans fv
      have vtp1 : PNd v (src + 64 * (g % 512)) tp.1 :=
        ht1.frame fsv.2 (by omega) (by intro q hq; simp only [mgR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have vtp2 : PNd v (src + 64 * (g % 512) + 32) tp.2 :=
        ht2.frame fsv.2 (by omega) (by intro q hq; simp only [mgR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have hlc := lcall_run hc (s := v) (R := pcP 149) rfl (by pev [v, bMLCall.res]; decide) hsrc
        ((fsv.1 .x8 (by decide)).trans h8) ((fsv.1 .x20 (by decide)).trans h20) hgB vtp1 vtp2
        ((fsv.1 .x28 (by decide)).trans h28) ((fv0.1 .x29 (by decide)).trans (u29 hj))
      exact (PRun.steps stC le_rfl (PRun.andThen (c := 65) hlc fun w ans ⟨wp, wout, fw⟩ => by
        have fw' : PFr laneClob mgR v w := fw.weaken (by decide) (by
          intro q hq; simp at hq; subst hq; exact ⟨(0x1000, 0x1060), by simp [mgR], le_rfl, le_rfl⟩)
        have hbw29 : w.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j)) :=
          (fw.1 .x29 (by decide)).trans ((fv0.1 .x29 (by decide)).trans (u29 hj))
        have hbw30 : w.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) :=
          (fw.1 .x30 (by decide)).trans ((fsv.1 .x30 (by decide)).trans h30)
        have hbw31 : w.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) :=
          (fw.1 .x31 (by decide)).trans ((fv0.1 .x31 (by decide)).trans u31)
        obtain ⟨t, stb, tp', t29, t31, tnd, trq, ft⟩ :=
          mlane_body hc hhp h1 h2 hU hg hj3 hj wp wout hbw29 hbw30 hbw31
        have ft' : PFr laneClob mgR w t := ft.weaken (fun _ h => h) (by
          intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], by omega, by omega⟩
          · exact ⟨(0x40000, 0x40100), by simp [mgR], by omega, by omega⟩)
        refine ⟨t, 47, by decide, stb, tp', t29, t31, fun k hk3 hk => ?_, (fsv.trans fw').trans ft'⟩
        rw [getD_push, hlen]
        by_cases hkj : k < j
        · rw [if_pos (by omega)]
          have ⟨pnd, prq⟩ := und k hk3 hkj
          refine ⟨((pnd.frame fv0.2 (by omega) (by simp)).frame fw.2 (by omega) (by simp; omega)).frame
              ft.2 (by omega) (by simp; omega), ?_⟩
          exact ((readPair_frame ft.2 (by omega) (by simp; omega)).trans
            ((readPair_frame fw.2 (by omega) (by simp; omega)).trans
              (readPair_frame fv0.2 (by omega) (by simp)))).trans prq
        · have hke : k = j := by omega
          subst k; rw [if_neg (by omega), if_pos (by omega)]; exact ⟨tnd, trq⟩)).mono (by decide) le_rfl fun _ _ h => h)
    ⟨rfl, fun _ => u0_29, u0_31, fun _ h3 hlt => by omega, f0⟩
  refine (PRun.steps stP le_rfl hlp).mono le_rfl le_rfl ?_
  rintro t hs ⟨hlen, tp', _, t31, tnd, ft⟩
  exact ⟨hlen, tp', t31, tnd, ft⟩

abbrev synClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x30]
abbrev bodyClob : List Reg := [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x30]

theorem pneg (a n : Nat) (hn : 2 ^ 64 - 4096 ≤ n) (hlt : n < 2 ^ 64) (ha : 2 ^ 64 - n ≤ a) (ha' : a < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 n = BitVec.ofNat 64 (a - (2 ^ 64 - n)) := by
  have h : n = 2 ^ 64 - (2 ^ 64 - n) := by omega
  rw [h, psub_imm (by omega) ha']
  apply congrArg (BitVec.ofNat 64); omega

/-- Yukon MA: the body's first block (product, shifts, operand pointers) for the two (constant, shift) pairs the
sites pass. -/
theorem bodyA_regs {s : MachineState} {m K : Word} {t ot base : Nat}
    (hk : (K = 135#64 ∧ t = 7) ∨ (K = 18225#64 ∧ t = 14))
    (h5 : s.getReg .x5 = 0x40000#64) (h10 : s.getReg .x10 = m) (h6 : s.getReg .x6 = K)
    (h7 : s.getReg .x7 = W t) (h11 : s.getReg .x11 = W ot) (h31 : s.getReg .x31 = W base) :
    (bBodyA.res.toState s).getReg .x13 = (scaledT m K (64 - t) t).l ∧
      (bBodyA.res.toState s).getReg .x14 = (scaledT m K (64 - t) t).m ∧
      (bBodyA.res.toState s).getReg .x15 = (scaledT m K (64 - t) t).h ∧
      (bBodyA.res.toState s).getReg .x12 = W (base + ot) ∧
      (bBodyA.res.toState s).getReg .x10 = s.getMem (W (0x40000 + ot)) ∧
      (bBodyA.res.toState s).getReg .x11 = s.getMem (W (0x40000 + ot + 8)) := by
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · pev [bBodyA.res, h5, h10, h6, h7, h11, h31]
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [bv_ofNat_add]
    · rw [bv_ofNat_add]
    · rw [bv_ofNat_add, bv_ofNat_add]

theorem body_run (hc : Pa im) {s : MachineState} {m K : Word} {t ot b o base : Nat} {R : Word}
    {q : Pair} {A B : Trio} {nd : Node}
    (hk : (K = 135#64 ∧ t = 7) ∨ (K = 18225#64 ∧ t = 14))
    (hpc : s.pc = pcP 250) (h5 : s.getReg .x5 = 0x40000#64) (h10 : s.getReg .x10 = m)
    (h6 : s.getReg .x6 = K) (h7 : s.getReg .x7 = W t)
    (h11 : s.getReg .x11 = W ot) (h16 : s.getReg .x16 = W b) (h17 : s.getReg .x17 = W o)
    (h31 : s.getReg .x31 = W base) (h1 : s.getReg .x1 = R) (hR : R &&& 18446744073709551614#64 = R)
    (hot : ot % 8 = 0) (hot' : ot + 16 ≤ 0x10000) (hbo : 256 ≤ base + ot) (hbo' : base + ot ≤ 0x1000000)
    (hba : base % 8 = 0)
    (hb : b % 8 = 0) (hb' : b + 24 ≤ 0x1000000) (ho : o % 8 = 0) (ho' : o + 24 ≤ 0x1000000)
    (hq0 : s.getMem (W (0x40000 + ot)) = q.1) (hq1 : s.getMem (W (0x40000 + ot + 8)) = q.2)
    (hA0 : s.getMem (W (base + ot - 256)) = A.l) (hA1 : s.getMem (W (base + ot - 248)) = A.m)
    (hA2 : s.getMem (W (base + ot - 240)) = A.h)
    (hB0 : s.getMem (W b) = B.l) (hB1 : s.getMem (W (b + 8)) = B.m) (hB2 : s.getMem (W (b + 16)) = B.h)
    (hnd : reduceT (plus3 (plus3 (plus2 (scaledT m K (64 - t) t) q) A) B) = limbs nd) :
    ∃ u, Steps im s 65 74 u ∧ u.pc = R ∧ PNd u o nd ∧ u.getReg .x5 = 0x40000#64 ∧ PFr synClob [(o, o + 24)] s u := by
  obtain ⟨a13, a14, a15, a12, a10, a11⟩ := bodyA_regs hk h5 h10 h6 h7 h11 h31
  have stA0 := pblk bBodyA hc (by decide) hpc (by
    pev [bBodyA.res, h5, h11, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let u1a := bBodyA.res.toState s
  have stA1 := pblk bAdd8 hc (by decide) (s := u1a) rfl trivial
  let u1 := bAdd8.res.toState u1a
  have stA := stA0.trans stA1
  have g1 : PFr bodyClob [] s u1 :=
    (pfrR (cl := bodyClob) rfl rfl _).trans (pfrR (cl := bodyClob) rfl rfl _)
  have m1 : ∀ x, u1.getMem x = s.getMem x := fun x =>
    (SymState.memEq_of_nil rfl u1a _ x).trans (SymState.memEq_of_nil rfl s _ x)
  have u1_pc : u1.pc = pcP 263 := by pev [u1, u1a, bAdd8.res, bBodyA.res]; decide
  have ha1 : (u1.getReg .x13, u1.getReg .x14, u1.getReg .x15) =
      let p := plus2 (scaledT m K (64 - t) t) q; (p.l, p.m, p.h) := by
    have r13 : u1a.getReg .x13 = (scaledT m K (64 - t) t).l := a13
    have r14 : u1a.getReg .x14 = (scaledT m K (64 - t) t).m := a14
    have r15 : u1a.getReg .x15 = (scaledT m K (64 - t) t).h := a15
    have r10 : u1a.getReg .x10 = q.1 := a10.trans hq0
    have r11 : u1a.getReg .x11 = q.2 := a11.trans hq1
    pev [u1, bAdd8.res, r13, r14, r15, r10, r11]; rfl
  have g1b : PFr [.x6, .x7, .x13, .x14, .x15] [] u1a u1 := pfrR rfl rfl _
  have u1_12 : u1.getReg .x12 = W (base + ot) := (g1b.1 .x12 (by decide)).trans a12
  have stB0 := pblk bBodyB hc (by decide) (s := u1) u1_pc (by
    pev [bBodyB.res, u1_12]
    rw [pneg _ _ (by omega) (by omega) (by omega) (by omega), pneg _ _ (by omega) (by omega) (by omega) (by omega),
      pneg _ _ (by omega) (by omega) (by omega) (by omega)]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let u2a := bBodyB.res.toState u1
  have stB1 := pblk bAdd9 hc (by decide) (s := u2a) rfl trivial
  let u2 := bAdd9.res.toState u2a
  have stB := stB0.trans stB1
  have g2 : PFr bodyClob [] u1 u2 :=
    (pfrR (cl := bodyClob) rfl rfl _).trans (pfrR (cl := bodyClob) rfl rfl _)
  have m2 : ∀ x, u2.getMem x = s.getMem x := fun x =>
    (SymState.memEq_of_nil rfl u2a _ x).trans ((SymState.memEq_of_nil rfl u1 _ x).trans (m1 x))
  have u2_pc : u2.pc = pcP 267 := by pev [u2, u2a, bAdd9.res, bBodyB.res]; decide
  have ha2 : (u2.getReg .x13, u2.getReg .x14, u2.getReg .x15) =
      let p := plus3 (plus2 (scaledT m K (64 - t) t) q) A; (p.l, p.m, p.h) := by
    have r13 : u1.getReg .x13 = (plus2 (scaledT m K (64 - t) t) q).l := congrArg Prod.fst ha1
    have r14 : u1.getReg .x14 = (plus2 (scaledT m K (64 - t) t) q).m := congrArg (fun x => x.2.1) ha1
    have r15 : u1.getReg .x15 = (plus2 (scaledT m K (64 - t) t) q).h := congrArg (fun x => x.2.2) ha1
    have x0 : s.getMem (W (base + ot - 256)) = A.l := hA0
    have x1 : s.getMem (W (base + ot - 248)) = A.m := hA1
    have x2 : s.getMem (W (base + ot - 240)) = A.h := hA2
    generalize plus2 (scaledT m K (64 - t) t) q = pa at r13 r14 r15 ⊢
    pev [u2, u2a, bAdd9.res, bBodyB.res, m1, u1_12]
    rw [pneg _ _ (by omega) (by omega) (by omega) (by omega), pneg _ _ (by omega) (by omega) (by omega) (by omega),
      pneg _ _ (by omega) (by omega) (by omega) (by omega)]
    rw [show 2 ^ 64 - 18446744073709551360 = 256 by decide,
        show 2 ^ 64 - 18446744073709551368 = 248 by decide,
        show 2 ^ 64 - 18446744073709551376 = 240 by decide]
    simp only [r13, r14, r15, x0, x1, x2]; rfl
  have u2_16 : u2.getReg .x16 = W b :=
    (g2.1 .x16 (by decide)).trans ((g1.1 .x16 (by decide)).trans h16)
  have stC0 := pblk bBodyC hc (by decide) (s := u2) u2_pc (by
    pev [bBodyC.res, u2_16, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let u3a := bBodyC.res.toState u2
  have stC1 := pblk bAdd9 hc (by decide) (s := u3a) rfl trivial
  let u3b := bAdd9.res.toState u3a
  have u3b_pc : u3b.pc = pcP 271 := by pev [u3b, u3a, bAdd9.res, bBodyC.res]; decide
  have stC2 := pblk bBodyCJ hc (by decide) (s := u3b) u3b_pc trivial
  let u3 := bBodyCJ.res.toState u3b
  have stC := (stC0.trans stC1).trans stC2
  have g3 : PFr bodyClob [] u2 u3 :=
    ((pfrR (cl := bodyClob) rfl rfl _).trans (pfrR (cl := bodyClob) rfl rfl _)).trans (pfrR (cl := bodyClob) rfl rfl _)
  have ha3 : (u3.getReg .x13, u3.getReg .x14, u3.getReg .x15) =
      let p := plus3 (plus3 (plus2 (scaledT m K (64 - t) t) q) A) B; (p.l, p.m, p.h) := by
    have r13 : u2.getReg .x13 = (plus3 (plus2 (scaledT m K (64 - t) t) q) A).l := congrArg Prod.fst ha2
    have r14 : u2.getReg .x14 = (plus3 (plus2 (scaledT m K (64 - t) t) q) A).m := congrArg (fun x => x.2.1) ha2
    have r15 : u2.getReg .x15 = (plus3 (plus2 (scaledT m K (64 - t) t) q) A).h := congrArg (fun x => x.2.2) ha2
    generalize plus3 (plus2 (scaledT m K (64 - t) t) q) A = pa at r13 r14 r15 ⊢
    pev [u3, u3b, u3a, bBodyCJ.res, bAdd9.res, bBodyC.res, m2, u2_16, bv_ofNat_add]
    simp only [r13, r14, r15, hB0, hB1, hB2]; rfl
  have u3_17 : u3.getReg .x17 = W o :=
    (g3.1 .x17 (by decide)).trans ((g2.1 .x17 (by decide)).trans ((g1.1 .x17 (by decide)).trans h17))
  have u3_1 : u3.getReg .x1 = R :=
    (g3.1 .x1 (by decide)).trans ((g2.1 .x1 (by decide)).trans ((g1.1 .x1 (by decide)).trans h1))
  have u3_5 : u3.getReg .x5 = 0x40000#64 :=
    (g3.1 .x5 (by decide)).trans ((g2.1 .x5 (by decide)).trans ((g1.1 .x5 (by decide)).trans h5))
  have stE := pblk bBodyE hc (by decide) (s := u3) rfl (by
    pev [bBodyE.res, u3_17, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let v := bBodyE.res.toState u3
  have r13 : u3.getReg .x13 = (plus3 (plus3 (plus2 (scaledT m K (64 - t) t) q) A) B).l := congrArg Prod.fst ha3
  have r14 : u3.getReg .x14 = (plus3 (plus3 (plus2 (scaledT m K (64 - t) t) q) A) B).m := congrArg (fun x => x.2.1) ha3
  have r15 : u3.getReg .x15 = (plus3 (plus3 (plus2 (scaledT m K (64 - t) t) q) A) B).h := congrArg (fun x => x.2.2) ha3
  generalize plus3 (plus3 (plus2 (scaledT m K (64 - t) t) q) A) B = pt at hnd r13 r14 r15
  have hmE : ∀ x, v.getMem x = memEval u3 bBodyE.res.st.mem x := fun _ => rfl
  obtain ⟨vnd, vm⟩ := store3 (t := v) (a := o) (nd := nd) hmE (by omega)
    (by pev [u3_17, BitVec.add_zero]) (by pev [u3_17, bv_ofNat_add]) (by pev [u3_17, bv_ofNat_add])
    (by pev [r13]; exact congrArg Trio.l hnd)
    (by pev [r14, r15]; exact congrArg Trio.m hnd)
    (by pev [r14, r15]; exact congrArg Trio.h hnd)
  have vpc : v.pc = R := by pev [v, bBodyE.res, u3_1]; exact hR
  have gE : RegsPreserved [.x6, .x7, .x14, .x15] u3 v := SymState.regsPreserved rfl u3 _
  have v5 : v.getReg .x5 = 0x40000#64 := (gE .x5 (by decide)).trans u3_5
  refine ⟨v, ((stA.trans stB).trans stC).trans stE, vpc, vnd, v5, ?_⟩
  exact (((g1.trans g2).trans g3).weaken (fun r hr => by
      simp only [bodyClob, synClob, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide) (by simp [PSub])).trans
    ⟨gE.mono (by decide), vm⟩

theorem syn0_run (hc : Pa im) {s : MachineState} {g : Nat} {h3 h4 : BitVec 256}
    (hg : g < 1024) (hpc : s.pc = pcP 196) (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hx3 : PNd s (0xb0000 + 256 * g + 32 * 3) (mergeNodeOf h3))
    (hx4 : PNd s (0xb0000 + 256 * g + 32 * 4) (mergeNodeOf h4))
    (hq3 : readPair s (W (0x40000 + 32 * 3)) = rq56 h3)
    (hq4 : readPair s (W (0x40000 + 32 * 4)) = rq56 h4) :
    ∃ t, Steps im s 73 82 t ∧ t.pc = pcP 204 ∧ t.getReg .x5 = 0x40000#64 ∧
      PNd t (0xb0000 + 256 * g) (smSyn (smA 0) h3 h4) ∧
      PFr synClob [(0xb0000 + 256 * g, 0xb0000 + 256 * g + 24)] s t := by
  have st0 := pblk bSite0 hc (by decide) hpc (by pev [bSite0.res, bv_ofNat_add] <;> decide)
  let u := bSite0.res.toState s
  have f0 : PFr synClob [] s u := pfrR rfl rfl _
  have m0 : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have u31 : u.getReg .x31 = W (0xb0000 + 256 * (g + 1)) := (f0.1 .x31 (by decide)).trans h31
  have qm : s.getMem (W (0x40000 + 32 * 3)) = (rq56 h3).1 := by
    have e := congrArg Prod.fst hq3; simp only [readPair, bv_ofNat_add] at e; exact e
  have q0 : u.getMem (W (0x40000 + 128)) = (rq56 h4).1 := by
    rw [m0]; exact congrArg Prod.fst hq4
  have q1 : u.getMem (W (0x40000 + 128 + 8)) = (rq56 h4).2 := by
    have e := congrArg Prod.snd hq4; simp only [readPair, bv_ofNat_add] at e; rw [m0]; exact e
  have e4 := (red56_spec h4).1
  have e3 := (red56_spec h3).1
  have a0 : u.getMem (W (0xb0000 + 256 * (g + 1) + 128 - 256)) = (rx56 h4).l := by
    rw [m0, show 0xb0000 + 256 * (g + 1) + 128 - 256 = 0xb0000 + 256 * g + 32 * 4 by omega, hx4.1, e4]; rfl
  have a1 : u.getMem (W (0xb0000 + 256 * (g + 1) + 128 - 248)) = (rx56 h4).m := by
    rw [m0, show 0xb0000 + 256 * (g + 1) + 128 - 248 = 0xb0000 + 256 * g + 32 * 4 + 8 by omega, hx4.2.1, e4]; rfl
  have a2 : u.getMem (W (0xb0000 + 256 * (g + 1) + 128 - 240)) = (rx56 h4).h := by
    rw [m0, show 0xb0000 + 256 * (g + 1) + 128 - 240 = 0xb0000 + 256 * g + 32 * 4 + 16 by omega, hx4.2.2, e4]; rfl
  have b0 : u.getMem (W (0xb0000 + 256 * g + 96)) = (rx56 h3).l := by
    rw [m0, show 0xb0000 + 256 * g + 96 = 0xb0000 + 256 * g + 32 * 3 by omega, hx3.1, e3]; rfl
  have b1 : u.getMem (W (0xb0000 + 256 * g + 96 + 8)) = (rx56 h3).m := by
    rw [m0, show 0xb0000 + 256 * g + 96 + 8 = 0xb0000 + 256 * g + 32 * 3 + 8 by omega, hx3.2.1, e3]; rfl
  have b2 : u.getMem (W (0xb0000 + 256 * g + 96 + 16)) = (rx56 h3).h := by
    rw [m0, show 0xb0000 + 256 * g + 96 + 16 = 0xb0000 + 256 * g + 32 * 3 + 16 by omega, hx3.2.2, e3]; rfl
  have u5 : u.getReg .x5 = 0x40000#64 := by pev [u, bSite0.res, bv_ofNat_add]
  have u10 : u.getReg .x10 = (rq56 h3).1 := by pev [u, bSite0.res, bv_ofNat_add]; exact qm
  have u6 : u.getReg .x6 = 135#64 := by pev [u, bSite0.res, bv_ofNat_add]
  have u7 : u.getReg .x7 = W 7 := by pev [u, bSite0.res, bv_ofNat_add]
  have u11 : u.getReg .x11 = W 128 := by pev [u, bSite0.res, bv_ofNat_add]
  have u16 : u.getReg .x16 = W (0xb0000 + 256 * g + 96) := by
    pev [u, bSite0.res, h31]
    rw [synNeg hg _ (by omega) (by omega)] <;> (apply congrArg W; omega)
  have u17 : u.getReg .x17 = W (0xb0000 + 256 * g) := by
    pev [u, bSite0.res, h31]
    rw [synNeg hg _ (by omega) (by omega)] <;> (apply congrArg W; omega)
  have u1 : u.getReg .x1 = pcP 204 := by pev [u, bSite0.res, bv_ofNat_add] <;> decide
  have upc : u.pc = pcP 250 := by pev [u, bSite0.res, bv_ofNat_add] <;> decide
  obtain ⟨v, stB, vpc, vnd, v5, fv⟩ := body_run (t := 7) (ot := 128) (b := 0xb0000 + 256 * g + 96)
    (o := 0xb0000 + 256 * g) (base := 0xb0000 + 256 * (g + 1)) hc (Or.inl ⟨rfl, rfl⟩) upc u5 u10 u6 u7 u11 u16 u17 u31 u1
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    q0 q1 a0 a1 a2 b0 b1 b2 (synT_eq 0 h3 h4)
  exact ⟨v, st0.trans stB, vpc, v5, vnd, f0.weaken (fun _ h => h) (by simp [PSub]) |>.trans fv⟩

theorem syn1_run (hc : Pa im) {s : MachineState} {g : Nat} {h3 h5 : BitVec 256}
    (hg : g < 1024) (hr5 : s.getReg .x5 = 0x40000#64) (hpc : s.pc = pcP 204) (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hx3 : PNd s (0xb0000 + 256 * g + 32 * 3) (mergeNodeOf h3))
    (hx5 : PNd s (0xb0000 + 256 * g + 32 * 5) (mergeNodeOf h5))
    (hq3 : readPair s (W (0x40000 + 32 * 3)) = rq56 h3)
    (hq5 : readPair s (W (0x40000 + 32 * 5)) = rq56 h5) :
    ∃ t, Steps im s 73 82 t ∧ t.pc = pcP 212 ∧ t.getReg .x5 = 0x40000#64 ∧
      PNd t (0xb0000 + 256 * g + 32) (smSyn (smA 1) h3 h5) ∧
      PFr synClob [(0xb0000 + 256 * g + 32, 0xb0000 + 256 * g + 32 + 24)] s t := by
  have st0 := pblk bSite1 hc (by decide) hpc (by pev [bSite1.res, bv_ofNat_add, hr5] <;> decide)
  let u := bSite1.res.toState s
  have f0 : PFr synClob [] s u := pfrR rfl rfl _
  have m0 : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have u31 : u.getReg .x31 = W (0xb0000 + 256 * (g + 1)) := (f0.1 .x31 (by decide)).trans h31
  have qm : s.getMem (W (0x40000 + 32 * 3 + 8)) = (rq56 h3).2 := by
    have e := congrArg Prod.snd hq3; simp only [readPair, bv_ofNat_add] at e; exact e
  have q0 : u.getMem (W (0x40000 + 160)) = (rq56 h5).1 := by
    rw [m0]; exact congrArg Prod.fst hq5
  have q1 : u.getMem (W (0x40000 + 160 + 8)) = (rq56 h5).2 := by
    have e := congrArg Prod.snd hq5; simp only [readPair, bv_ofNat_add] at e; rw [m0]; exact e
  have e5 := (red56_spec h5).1
  have e3 := (red56_spec h3).1
  have a0 : u.getMem (W (0xb0000 + 256 * (g + 1) + 160 - 256)) = (rx56 h5).l := by
    rw [m0, show 0xb0000 + 256 * (g + 1) + 160 - 256 = 0xb0000 + 256 * g + 32 * 5 by omega, hx5.1, e5]; rfl
  have a1 : u.getMem (W (0xb0000 + 256 * (g + 1) + 160 - 248)) = (rx56 h5).m := by
    rw [m0, show 0xb0000 + 256 * (g + 1) + 160 - 248 = 0xb0000 + 256 * g + 32 * 5 + 8 by omega, hx5.2.1, e5]; rfl
  have a2 : u.getMem (W (0xb0000 + 256 * (g + 1) + 160 - 240)) = (rx56 h5).h := by
    rw [m0, show 0xb0000 + 256 * (g + 1) + 160 - 240 = 0xb0000 + 256 * g + 32 * 5 + 16 by omega, hx5.2.2, e5]; rfl
  have b0 : u.getMem (W (0xb0000 + 256 * g + 96)) = (rx56 h3).l := by
    rw [m0, show 0xb0000 + 256 * g + 96 = 0xb0000 + 256 * g + 32 * 3 by omega, hx3.1, e3]; rfl
  have b1 : u.getMem (W (0xb0000 + 256 * g + 96 + 8)) = (rx56 h3).m := by
    rw [m0, show 0xb0000 + 256 * g + 96 + 8 = 0xb0000 + 256 * g + 32 * 3 + 8 by omega, hx3.2.1, e3]; rfl
  have b2 : u.getMem (W (0xb0000 + 256 * g + 96 + 16)) = (rx56 h3).h := by
    rw [m0, show 0xb0000 + 256 * g + 96 + 16 = 0xb0000 + 256 * g + 32 * 3 + 16 by omega, hx3.2.2, e3]; rfl
  have u5 : u.getReg .x5 = 0x40000#64 := by pev [u, bSite1.res, bv_ofNat_add, hr5]
  have u10 : u.getReg .x10 = (rq56 h3).2 := by pev [u, bSite1.res, bv_ofNat_add, hr5]; exact qm
  have u6 : u.getReg .x6 = 18225#64 := by pev [u, bSite1.res, bv_ofNat_add, hr5]
  have u7 : u.getReg .x7 = W 14 := by pev [u, bSite1.res, bv_ofNat_add, hr5]
  have u11 : u.getReg .x11 = W 160 := by pev [u, bSite1.res, bv_ofNat_add, hr5]
  have u16 : u.getReg .x16 = W (0xb0000 + 256 * g + 96) := by
    pev [u, bSite1.res, hr5, h31]
    rw [synNeg hg _ (by omega) (by omega)] <;> (apply congrArg W; omega)
  have u17 : u.getReg .x17 = W (0xb0000 + 256 * g + 32) := by
    pev [u, bSite1.res, hr5, h31]
    rw [synNeg hg _ (by omega) (by omega)] <;> (apply congrArg W; omega)
  have u1 : u.getReg .x1 = pcP 212 := by pev [u, bSite1.res, bv_ofNat_add, hr5] <;> decide
  have upc : u.pc = pcP 250 := by pev [u, bSite1.res, bv_ofNat_add, hr5] <;> decide
  obtain ⟨v, stB, vpc, vnd, v5, fv⟩ := body_run (t := 14) (ot := 160) (b := 0xb0000 + 256 * g + 96)
    (o := 0xb0000 + 256 * g + 32) (base := 0xb0000 + 256 * (g + 1)) hc (Or.inr ⟨rfl, rfl⟩) upc u5 u10 u6 u7 u11 u16 u17 u31 u1
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    q0 q1 a0 a1 a2 b0 b1 b2 (synT_eq 1 h3 h5)
  exact ⟨v, st0.trans stB, vpc, v5, vnd, f0.weaken (fun _ h => h) (by simp [PSub]) |>.trans fv⟩

theorem syn2_run (hc : Pa im) {s : MachineState} {g : Nat} {h6 h7 : BitVec 256}
    (hg : g < 1024) (hr5 : s.getReg .x5 = 0x40000#64) (hpc : s.pc = pcP 212) (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hx6 : PNd s (0xb0000 + 256 * g + 32 * 6) (mergeNodeOf h6))
    (hx7 : PNd s (0xb0000 + 256 * g + 32 * 7) (mergeNodeOf h7))
    (hq6 : readPair s (W (0x40000 + 32 * 6)) = rq56 h6)
    (hq7 : readPair s (W (0x40000 + 32 * 7)) = rq56 h7) :
    ∃ t, Steps im s 72 81 t ∧ t.pc = pcP 219 ∧
      PNd t (0xb0000 + 256 * g + 64) (smSyn (smA 2) h6 h7) ∧
      PFr synClob [(0xb0000 + 256 * g + 64, 0xb0000 + 256 * g + 64 + 24)] s t := by
  have st0 := pblk bSite2 hc (by decide) hpc (by pev [bSite2.res, bv_ofNat_add, hr5] <;> decide)
  let u := bSite2.res.toState s
  have f0 : PFr synClob [] s u := pfrR rfl rfl _
  have m0 : ∀ x, u.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have u31 : u.getReg .x31 = W (0xb0000 + 256 * (g + 1)) := (f0.1 .x31 (by decide)).trans h31
  have qm : s.getMem (W (0x40000 + 32 * 6)) = (rq56 h6).1 := by
    have e := congrArg Prod.fst hq6; simp only [readPair, bv_ofNat_add] at e; exact e
  have q0 : u.getMem (W (0x40000 + 224)) = (rq56 h7).1 := by
    rw [m0]; exact congrArg Prod.fst hq7
  have q1 : u.getMem (W (0x40000 + 224 + 8)) = (rq56 h7).2 := by
    have e := congrArg Prod.snd hq7; simp only [readPair, bv_ofNat_add] at e; rw [m0]; exact e
  have e7 := (red56_spec h7).1
  have e6 := (red56_spec h6).1
  have a0 : u.getMem (W (0xb0000 + 256 * (g + 1) + 224 - 256)) = (rx56 h7).l := by
    rw [m0, show 0xb0000 + 256 * (g + 1) + 224 - 256 = 0xb0000 + 256 * g + 32 * 7 by omega, hx7.1, e7]; rfl
  have a1 : u.getMem (W (0xb0000 + 256 * (g + 1) + 224 - 248)) = (rx56 h7).m := by
    rw [m0, show 0xb0000 + 256 * (g + 1) + 224 - 248 = 0xb0000 + 256 * g + 32 * 7 + 8 by omega, hx7.2.1, e7]; rfl
  have a2 : u.getMem (W (0xb0000 + 256 * (g + 1) + 224 - 240)) = (rx56 h7).h := by
    rw [m0, show 0xb0000 + 256 * (g + 1) + 224 - 240 = 0xb0000 + 256 * g + 32 * 7 + 16 by omega, hx7.2.2, e7]; rfl
  have b0 : u.getMem (W (0xb0000 + 256 * g + 192)) = (rx56 h6).l := by
    rw [m0, show 0xb0000 + 256 * g + 192 = 0xb0000 + 256 * g + 32 * 6 by omega, hx6.1, e6]; rfl
  have b1 : u.getMem (W (0xb0000 + 256 * g + 192 + 8)) = (rx56 h6).m := by
    rw [m0, show 0xb0000 + 256 * g + 192 + 8 = 0xb0000 + 256 * g + 32 * 6 + 8 by omega, hx6.2.1, e6]; rfl
  have b2 : u.getMem (W (0xb0000 + 256 * g + 192 + 16)) = (rx56 h6).h := by
    rw [m0, show 0xb0000 + 256 * g + 192 + 16 = 0xb0000 + 256 * g + 32 * 6 + 16 by omega, hx6.2.2, e6]; rfl
  have u5 : u.getReg .x5 = 0x40000#64 := by pev [u, bSite2.res, bv_ofNat_add, hr5]
  have u10 : u.getReg .x10 = (rq56 h6).1 := by pev [u, bSite2.res, bv_ofNat_add, hr5]; exact qm
  have u6 : u.getReg .x6 = 135#64 := by pev [u, bSite2.res, bv_ofNat_add, hr5]
  have u7 : u.getReg .x7 = W 7 := by pev [u, bSite2.res, bv_ofNat_add, hr5]
  have u11 : u.getReg .x11 = W 224 := by pev [u, bSite2.res, bv_ofNat_add, hr5]
  have u16 : u.getReg .x16 = W (0xb0000 + 256 * g + 192) := by
    pev [u, bSite2.res, hr5, h31]
    rw [synNeg hg _ (by omega) (by omega)] <;> (apply congrArg W; omega)
  have u17 : u.getReg .x17 = W (0xb0000 + 256 * g + 64) := by
    pev [u, bSite2.res, hr5, h31]
    rw [synNeg hg _ (by omega) (by omega)] <;> (apply congrArg W; omega)
  have u1 : u.getReg .x1 = pcP 219 := by pev [u, bSite2.res, bv_ofNat_add, hr5] <;> decide
  have upc : u.pc = pcP 250 := by pev [u, bSite2.res, bv_ofNat_add, hr5] <;> decide
  obtain ⟨v, stB, vpc, vnd, v5, fv⟩ := body_run (t := 7) (ot := 224) (b := 0xb0000 + 256 * g + 192)
    (o := 0xb0000 + 256 * g + 64) (base := 0xb0000 + 256 * (g + 1)) hc (Or.inl ⟨rfl, rfl⟩) upc u5 u10 u6 u7 u11 u16 u17 u31 u1
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    q0 q1 a0 a1 a2 b0 b1 b2 (synT_eq 2 h6 h7)
  exact ⟨v, st0.trans stB, vpc, vnd, f0.weaken (fun _ h => h) (by simp [PSub]) |>.trans fv⟩

theorem maskedGroup_run (hc : Pa im) {s : MachineState} {gd : Item} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 144) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) :
    let lf := g % 2 ^ roundL r
    PRun im s (do
        let hs ← seqM (fun j => hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2)) 5 3
        pure ((List.range 8).map (smValue fun j => hs.getD (j - 3) 0)))
      740 5 fun t ns =>
        t.pc = pcP 379 ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧
        PFr (.x30 :: laneClob) [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)] s t := by
  intro lf
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega)
  let mgR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)]
  have hml := maskedLanes_run hc h1 h2 hg hsrc ht1 ht2 hpc h8 h20 h28 h29 h30 h31
  refine (PRun.bind hml (K' := 246) (B' := 0) fun u hs ⟨_, up, u31, und, fu⟩ => by
    have hq_frame : ∀ {a b : MachineState} {lo hi k : Nat},
        MemEqOutside [(lo, hi)] a b → 0x40100 ≤ lo → 3 ≤ k → k < 8 →
        readPair a (W (0x40000 + 32 * k)) = rq56 (hs.getD (k - 3) 0) →
        readPair b (W (0x40000 + 32 * k)) = rq56 (hs.getD (k - 3) 0) :=
      fun hm hlo hk3 hk hq => (readPair_frame hm (by omega) (by simp; omega)).trans hq
    obtain ⟨v1, st0, v1p, v1_5, nd0, f0⟩ := syn0_run hc hgB up u31 (und 3 (by decide) (by decide)).1
      (und 4 (by decide) (by decide)).1 (und 3 (by decide) (by decide)).2 (und 4 (by decide) (by decide)).2
    have v1_31 : v1.getReg .x31 = W (0xb0000 + 256 * (g + 1)) := (f0.1 .x31 (by decide)).trans u31
    obtain ⟨v2, st1, v2p, v2_5, nd1, f1⟩ := syn1_run hc hgB v1_5 v1p v1_31
      ((und 3 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp))
      ((und 5 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp))
      (hq_frame f0.2 (by omega) (by decide) (by decide) (und 3 (by decide) (by decide)).2)
      (hq_frame f0.2 (by omega) (by decide) (by decide) (und 5 (by decide) (by decide)).2)
    have v2_31 : v2.getReg .x31 = W (0xb0000 + 256 * (g + 1)) := (f1.1 .x31 (by decide)).trans v1_31
    obtain ⟨v3, st2, v3p, nd2, f2⟩ := syn2_run hc hgB v2_5 v2p v2_31
      (((und 6 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp))
      (((und 7 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp))
      (hq_frame f1.2 (by omega) (by decide) (by decide) (hq_frame f0.2 (by omega) (by decide) (by decide) (und 6 (by decide) (by decide)).2))
      (hq_frame f1.2 (by omega) (by decide) (by decide) (hq_frame f0.2 (by omega) (by decide) (by decide) (und 7 (by decide) (by decide)).2))
    have stJ := pblk bSiteX hc (by decide) v3p trivial
    let t := bSiteX.res.toState v3
    have fJ : PFr [] [] v3 t := pfrR rfl rfl _
    have hstep := ((st0.trans st1).trans st2).trans stJ
    change Steps im u (73 + 73 + 72 + 1) (82 + 82 + 81 + 1) t at hstep
    have fu' : PFr (.x30 :: laneClob) mgR s u := fu.weaken (by decide) (fun _ h => ⟨_, h, le_rfl, le_rfl⟩)
    have f0' : PFr (.x30 :: laneClob) mgR u v1 := f0.weaken (by decide) (by intro q hq; simp at hq; subst hq; exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], le_rfl, by omega⟩)
    have f1' : PFr (.x30 :: laneClob) mgR v1 v2 := f1.weaken (by decide) (by intro q hq; simp at hq; subst hq; exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], by omega, by omega⟩)
    have f2' : PFr (.x30 :: laneClob) mgR v2 v3 := f2.weaken (by decide) (by intro q hq; simp at hq; subst hq; exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], by omega, by omega⟩)
    have fJ' : PFr (.x30 :: laneClob) mgR v3 t := fJ.weaken (by decide) (by simp [PSub])
    have fall : PFr (.x30 :: laneClob) mgR s t := (((fu'.trans f0').trans f1').trans f2').trans fJ'
    refine (PRun.steps hstep (by decide) (PRun.ret (a := (List.range 8).map (smValue fun j => hs.getD (j - 3) 0))
      ⟨rfl, (fJ.1 .x31 (by decide)).trans ((f2.1 .x31 (by decide)).trans v2_31), fun j hj => ?_, fall⟩)).mono
        (by decide) le_rfl fun _ _ h => h
    have hget : ((List.range 8).map (smValue fun j => hs.getD (j - 3) 0)).getD j 0 =
        smValue (fun k => hs.getD (k - 3) 0) j := by
      simp [List.getD_eq_getElem?_getD, hj]
    rw [hget]
    interval_cases j
    · exact ((nd0.frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact (nd1.frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact nd2.frame fJ.2 (by omega) (by simp)
    · exact ((((und 3 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact ((((und 4 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact ((((und 5 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact ((((und 6 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact ((((und 7 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)).mono
    (by decide) (by decide) fun _ _ h => h


abbrev grpClob : List Reg := .x20 :: .x28 :: .x30 :: laneClob

theorem group_run (hc : Pa im) {s : MachineState} {gd : Item} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 106) (h3 : s.getReg .x3 = W (smGroups gd.pos.U r))
    (h4 : s.getReg .x4 = W ((smMasks gd.pos.U).getD r 0))
    (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g) (h22 : s.getReg .x22 = W r)
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) (hpos : s.getMem 0x10e0#64 = W gd.pos.nat) :
    PRun im s (ftsGroupM gd.pos.U gd.pos.nat r g tp) 775 8 fun t ns =>
      t.pc = (if g + 1 < smGroups gd.pos.U r then pcP 106 else pcP 381) ∧
      t.getReg .x20 = W (g + 1) ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
      (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧
      PFr grpClob [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)] s t := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hsgB : smGroups gd.pos.U r ≤ 1024 := by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega
  let mgR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)]
  obtain ⟨u, k0, hk0, stH, up, u28, u29, u30, fH⟩ := groupHead_run hc h1 h2 hg hpc h4 h20 h22 hpos
  have fH' : PFr grpClob mgR s u := fH.weaken (by decide) (by simp [PSub])
  have ut1 : PNd u (src + 64 * (g % 512)) tp.1 := ht1.frame fH.2 (by omega) (by simp)
  have ut2 : PNd u (src + 64 * (g % 512) + 32) tp.2 := ht2.frame fH.2 (by omega) (by simp)
  have u8 : u.getReg .x8 = W src := (fH.1 .x8 (by decide)).trans h8
  have u20 : u.getReg .x20 = W g := (fH.1 .x20 (by decide)).trans h20
  have u31 : u.getReg .x31 = W (0xb0000 + 256 * g) := (fH.1 .x31 (by decide)).trans h31
  have finish : ∀ {K B : Nat} {p : OracleComp HashSpec (List Node)}, K ≤ 740 → B ≤ 8 →
      PRun im u p K B (fun v ns =>
        v.pc = pcP 379 ∧ v.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd v (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧ PFr (.x30 :: laneClob) mgR u v) →
      PRun im s p 775 8 fun t ns =>
        t.pc = (if g + 1 < smGroups gd.pos.U r then pcP 106 else pcP 381) ∧
        t.getReg .x20 = W (g + 1) ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧ PFr grpClob mgR s t := by
    intro K B p hK hB hrun
    refine (PRun.steps stH le_rfl (PRun.andThen (c := 2) hrun fun v ns ⟨vp, v31, vnd, fv⟩ => by
      have stN := pblk bGNext hc (by decide) vp trivial
      let t := bGNext.res.toState v
      have fN : PFr [.x20] [] v t := pfrR rfl rfl _
      have v3 : v.getReg .x3 = W (smGroups gd.pos.U r) := (fv.1 .x3 (by decide)).trans ((fH.1 .x3 (by decide)).trans h3)
      have v20 : v.getReg .x20 = W g := (fv.1 .x20 (by decide)).trans u20
      refine ⟨t, 2, le_rfl, stN, ?_, ?_, (fN.1 .x31 (by decide)).trans v31,
        fun j hj => (vnd j hj).frame fN.2 (by omega) (by simp),
        (fH'.trans (fv.weaken (by decide) (fun _ h => ⟨_, h, le_rfl, le_rfl⟩))).trans
          (fN.weaken (by decide) (by simp [PSub]))⟩
      · pev [t, bGNext.res, v3, v20, bv_ofNat_add, pult (show g + 1 < 2 ^ 64 by omega) (show smGroups gd.pos.U r < 2 ^ 64 by omega)]
        by_cases hlt : g + 1 < smGroups gd.pos.U r <;> simp [hlt] <;> rfl
      · pev [t, bGNext.res, v20, bv_ofNat_add])).mono (by omega) (by omega) fun _ _ h => h
  unfold ftsGroupM
  by_cases hm : smMaskedAt gd.pos.U r (g % 512) = true
  · rw [if_pos hm] at up ⊢
    exact finish le_rfl (by decide) (maskedGroup_run hc h1 h2 hg hsrc ut1 ut2 up u8 u20 u28 u29 u30 u31)
  · rw [if_neg hm] at up ⊢
    have hraw := rawGroup_run hc h1 h2 hg hsrc ut1 ut2 up u8 u20 u28 u29 u30 u31
    refine finish (by decide) le_rfl (hraw.mono le_rfl le_rfl fun v ns ⟨vp, v31, vnd, fv⟩ =>
      ⟨vp, v31, vnd, fv.weaken (by decide) (by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨(0x1000, 0x1060), by simp [mgR], le_rfl, le_rfl⟩
        · exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], le_rfl, le_rfl⟩)⟩)

theorem rowPass_run (hc : Pa im) {s : MachineState} {gd : Item} {src r : Nat} {tops : List (Node × Node)}
    (h1 : 1 ≤ r) (h2 : r < 14) (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (htlen : tops.length = nOwners gd.pos.U (r + 1)) (htp : TopsAt s src tops)
    (hpc : s.pc = pcP 84) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = 0#64)
    (h21 : s.getReg .x21 = W (nOwners gd.pos.U r)) (h22 : s.getReg .x22 = W r)
    (hpos : s.getMem 0x10e0#64 = W gd.pos.nat) (hul : s.getMem 0x1118#64 = W gd.pos.uLog) :
    PRun im s (ftsMergeRowM gd.pos.nat gd.pos.U r tops) (rowK r - 3) (rowB r) fun t mg =>
      t.pc = pc 51 ∧ t.getReg .x20 = 0#64 ∧ mg.length = smGroups gd.pos.U r ∧ RowAt t r mg ∧
      PFr prepClob rowR s t := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hsgB : smGroups gd.pos.U r ≤ if r = 1 then 1024 else 512 := by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega
  have hsgPos : 0 < smGroups gd.pos.U r := by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega
  have hsg1024 : smGroups gd.pos.U r ≤ 1024 := by split_ifs at hsgB <;> omega
  have ht512 : tops.length = 512 := by
    rw [htlen]; unfold nOwners; rw [if_neg (by omega), if_neg (by omega)]
  obtain ⟨u0, k0, hk0, st0, u0p, u0_4, u0_3, u0_31, f0⟩ := rowInit_run hc h1 h2 hpc h21 h22 hul
  have f0' : PFr prepClob rowR s u0 := f0.weaken (by decide) (by simp [PSub])
  let Inv (g : Nat) (mg : List (List Node)) (u : MachineState) : Prop :=
    u.pc = (if g < smGroups gd.pos.U r then pcP 106 else pcP 381) ∧
    u.getReg .x3 = W (smGroups gd.pos.U r) ∧ u.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) ∧
    u.getReg .x20 = W g ∧ u.getReg .x31 = W (0xb0000 + 256 * g) ∧
    (∀ k < g, ∀ j < 8, PNd u (0xb0000 + 256 * k + 32 * j) ((mg.getD k []).getD j 0)) ∧
    PFr prepClob rowR s u
  have hlp := PRun.seqFrom (im := im) (s := u0)
    (f := fun g => ftsGroupM gd.pos.U gd.pos.nat r g (tops.getD (g % 512) 0))
    (n := smGroups gd.pos.U r) (i0 := 0) (K := 775) (B := 8) Inv (fun g mg u _ hg hlen hI => by
      obtain ⟨up, u3, u4, u20, u31, und, fu⟩ := hI
      have hg' : g < smGroups gd.pos.U r := by omega
      rw [if_pos hg'] at up
      have hmod512 : g % 512 < 512 := Nat.mod_lt _ (by decide)
      have ⟨tp1, tp2⟩ := htp (g % 512) (by omega)
      have ut1 : PNd u (src + 64 * (g % 512)) (tops.getD (g % 512) 0).1 :=
        (pnd_iff.mp tp1).frame fu.2 (by omega) (by intro q hq; simp only [rowR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have ut2 : PNd u (src + 64 * (g % 512) + 32) (tops.getD (g % 512) 0).2 :=
        (pnd_iff.mp tp2).frame fu.2 (by omega) (by intro q hq; simp only [rowR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have hgr := group_run hc h1 h2 hg' hsrc ut1 ut2 up u3 u4 ((fu.1 .x8 (by decide)).trans h8) u20
        ((fu.1 .x22 (by decide)).trans h22) u31 ((pmem fu.2 (by decide) (by simp [rowR])).trans hpos)
      refine hgr.mono le_rfl le_rfl fun t ns ⟨tp', t20, t31, tnd, ft⟩ => ?_
      have ft' : PFr prepClob rowR u t := ft.weaken (by decide) (by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨(0x1000, 0x1060), by simp [rowR], le_rfl, le_rfl⟩
        · exact ⟨(0xb0000, 0xf0000), by simp [rowR], by omega, by omega⟩
        · exact ⟨(0x40000, 0x60000), by simp [rowR], le_rfl, by decide⟩)
      refine ⟨tp', (ft.1 .x3 (by decide)).trans u3, (ft.1 .x4 (by decide)).trans u4, t20, t31, fun k hk j hj => ?_, fu.trans ft'⟩
      rw [getD_push, hlen, Nat.sub_zero]
      by_cases hkg : k < g
      · rw [if_pos hkg]
        exact (und k hkg j hj).frame ft.2 (by omega) (by simp; omega)
      · have hke : k = g := by omega
        subst k; rw [if_neg (by omega), if_pos rfl]; exact tnd j hj)
    ⟨by rw [if_pos hsgPos]; exact u0p, u0_3, u0_4, (f0.1 .x20 (by decide)).trans h20, by simpa using u0_31,
      fun _ h => absurd h (Nat.not_lt_zero _), f0'⟩
  have hcostK : k0 + (smGroups gd.pos.U r * 775 + 3) ≤ rowK r - 3 := by
    unfold rowK; split_ifs at hsgB ⊢ <;> omega
  have hcostB : smGroups gd.pos.U r * 8 ≤ rowB r := by
    unfold rowB; split_ifs at hsgB ⊢ <;> omega
  unfold ftsMergeRowM
  refine (PRun.steps st0 le_rfl (PRun.andThen (c := 3) hlp fun v mg ⟨hlen, vp, _, _, _, _, vnd, fv⟩ => by
    rw [Nat.zero_add, if_neg (by omega)] at vp
    have stE := pblk bGExit hc (by decide) vp trivial
    have stX := pblk bExit hc (by decide) (s := bGExit.res.toState v) rfl trivial
    let t := bExit.res.toState (bGExit.res.toState v)
    have fE : PFr [.x20] [] v (bGExit.res.toState v) := pfrR rfl rfl _
    have fX : PFr [] [] (bGExit.res.toState v) t := pfrR rfl rfl _
    have ft : PFr prepClob rowR v t :=
      (fE.weaken (by decide) (by simp [PSub])).trans (fX.weaken (by decide) (by simp [PSub]))
    refine ⟨t, 3, le_rfl, stE.trans stX, by pev [t, bExit.res]; rfl,
      (fX.1 .x20 (by decide)).trans (by pev [bGExit.res]), hlen, fun _ _ k hk j hj => ?_, fv.trans ft⟩
    rw [hlen] at hk
    exact pnd_iff.mpr (((vnd k (by omega) j hj).frame fE.2 (by omega) (by simp)).frame fX.2 (by omega) (by simp)))).mono
      hcostK hcostB fun _ _ h => h

end RowPass


section Entry

pblock bEntry0 0 1
pblock bEntry1 1 2

theorem prepare_main (hc : Pa im) : RowRun im := by
  intro s seed gd r src dst tops hr hbuf hpc _ h20 hargs hro hdig hsd htp
  have hsp : (s.getReg .x2).toNat = 0xfa0000 := by rw [hargs.sp]; rfl
  let outR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000, 0xf0000), (0x40000, 0x60000), stk s 144]
  have hro_keep : ∀ {u}, MemEqOutside outR s u → BookMem u := fun {u} hm =>
    ro_frame hm (fun n hn => by
      simp only [outR, stk, hsp, List.mem_cons, List.not_mem_nil, or_false]
      unfold bookBase at hn
      rintro _ (rfl | rfl | rfl | rfl) <;> omega) hro
  have hdig_keep : ∀ {u}, MemEqOutside outR s u → DigMem u gd := fun {u} hm =>
    dig_frame hm (fun n h1 h2 h3 => by
      simp only [outR, stk, hsp, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl) <;> omega) hdig
  have htp_keep : ∀ {u}, MemEqOutside outR s u →
      r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt u src tops := fun {u} hm =>
    htp.imp id fun ⟨hl, ht⟩ => ⟨hl, tops_frame hm (by unfold buffers at hbuf; omega)
      (by rw [hl]; exact (nOwners_cap gd.pos (r + 1)).1.trans (by unfold nCap; split <;> decide))
      (fun n hn1 hn2 => by
        simp only [outR, stk, hsp, List.mem_cons, List.not_mem_nil, or_false]
        have hsrc : src = 0xa0000 ∨ src = 0xa8000 := hbuf.1
        rintro _ (rfl | rfl | rfl | rfl) <;> omega) ht⟩
  suffices PRun im s (prepareM seed gd r tops) (rowK r) (rowB r) fun u q =>
      u.pc = pc 51 ∧ u.getReg .x20 = 0 ∧ OwEnv u q.1 gd r src dst tops q.2 ∧ MemEqOutside outR s u by
    exact this.conseq le_rfl fun u q c ⟨⟨h1, h2, h3, h4⟩, hc⟩ _ => ⟨h1, h2, h3, h4, hc⟩
  have st0 := pblk bEntry0 hc (by decide) hpc trivial
  let u0 := bEntry0.res.toState s
  change Steps im s 1 1 u0 at st0
  have f0 : PFr [] [] s u0 := pfrR rfl rfl _
  have hp0 : u0.pc = if r = 0 then pcP 83 else pcP 1 := by
    pev [u0, bEntry0.res, hargs.h22]; clear * - hr; revert r; decide +kernel
  by_cases hr0 : r = 0
  · subst r
    rw [if_pos rfl] at hp0
    have stX := pblk bExit hc (by decide) hp0 trivial
    let t := bExit.res.toState u0
    change Steps im u0 1 1 t at stX
    have ft : PFr [] [] s t := f0.trans (pfrR rfl rfl _)
    have hme : MemEqOutside outR s t := fun a _ => ft.2 a (by simp)
    simp only [prepareM, if_neg (by decide : ¬ (0 : Nat) = 14), pure_bind, ftsMergeRowM,
      show smGroups gd.pos.U 0 = 0 from rfl, seqM]
    refine (PRun.steps (st0.trans stX) le_rfl (PRun.ret (a := ([], []))
      ⟨by pev [t, bExit.res]; rfl, (ft.1 .x20 (by decide)).trans h20,
       ⟨rfl, fun h => by omega, hro_keep hme, hdig_keep hme, fun h => by omega,
        args_of_prepClob hargs (ft.1.mono (by decide)), htp_keep hme⟩, hme⟩)).mono
      (by unfold rowK; decide) (by unfold rowB; decide) fun _ _ h => h
  rw [if_neg hr0] at hp0
  have st1 := pblk bEntry1 hc (by decide) hp0 trivial
  let u1 := bEntry1.res.toState u0
  change Steps im u0 2 2 u1 at st1
  have f1 : PFr [.x5] [] s u1 := (f0.weaken (by decide) (by simp [PSub])).trans (pfrR rfl rfl _)
  have hp1 : u1.pc = if r = 14 then pcP 3 else pcP 84 := by
    pev [u1, bEntry1.res, (f0.1 .x22 (by decide)).trans hargs.h22]
    clear * - hr hr0; revert r; decide +kernel
  by_cases hr14 : r = 14
  · subst r
    rw [if_pos rfl] at hp1
    have hrun := seeds_run hc (htPos_lt gd.pos) hp1
      ((f1.2 0x10e0#64 (by simp)).trans hdig.pos)
      (seed_frame f1.2 (by simp) hsd)
    simp only [prepareM, if_pos rfl, ftsMergeRowM, show smGroups gd.pos.U 14 = 0 from rfl, seqM, pure_bind]
    refine (PRun.steps (st0.trans st1) le_rfl (PRun.bind hrun (K' := 0) (B' := 0) fun t seeds ⟨tp, tsd, ft⟩ => by
      have fall : PFr prepClob outR s t :=
        (f1.weaken (by decide) (by simp [PSub])).trans
          (ft.weaken (by decide) (by
            intro q hq; simp only [seedR, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact ⟨(0x1000, 0x1060), by simp [outR], le_rfl, le_rfl⟩
            · exact ⟨(0x40000, 0x60000), by simp [outR], le_rfl, le_rfl⟩))
      exact PRun.ret ⟨tp, (ft.1 .x20 (by decide)).trans ((f1.1 .x20 (by decide)).trans h20),
        ⟨rfl, fun _ h => by omega, hro_keep fall.2, hdig_keep fall.2, fun _ => tsd,
         args_of_prepClob hargs fall.1, Or.inl rfl⟩, fall.2⟩)).mono
      (by unfold rowK SG_D; decide) (by unfold rowB D_CALLS; decide) fun _ _ h => h
  · rw [if_neg hr14] at hp1
    have h1 : 1 ≤ r := by omega
    have h2 : r < 14 := by omega
    obtain ⟨htlen, htps⟩ := htp.resolve_left hr14
    have hrun := rowPass_run hc h1 h2 hbuf.1 htlen
      (tops_frame f1.2 (by unfold buffers at hbuf; omega)
        (by rw [htlen]; exact (nOwners_cap gd.pos (r + 1)).1.trans (by unfold nCap; split <;> decide))
        (by simp) htps)
      hp1 ((f1.1 .x8 (by decide)).trans hargs.h8) ((f1.1 .x20 (by decide)).trans h20)
      ((f1.1 .x21 (by decide)).trans hargs.h21) ((f1.1 .x22 (by decide)).trans hargs.h22)
      ((f1.2 0x10e0#64 (by simp)).trans hdig.pos) ((f1.2 0x1118#64 (by simp)).trans hdig.uLog)
    simp only [prepareM, if_neg hr14, pure_bind]
    refine (PRun.steps (st0.trans st1) le_rfl (PRun.bind hrun (K' := 0) (B' := 0) fun t mg ⟨tp, t20, hlen, hrow, ft⟩ => by
      have fall : PFr prepClob outR s t :=
        (f1.weaken (by decide) (by simp [PSub])).trans
          (ft.weaken (fun _ h => h) (by
            intro q hq; simp only [rowR, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl
            · exact ⟨(0x1000, 0x1060), by simp [outR], le_rfl, le_rfl⟩
            · exact ⟨(0xb0000, 0xf0000), by simp [outR], le_rfl, le_rfl⟩
            · exact ⟨(0x40000, 0x60000), by simp [outR], le_rfl, le_rfl⟩))
      exact PRun.ret ⟨tp, t20,
        ⟨hlen, hrow, hro_keep fall.2, hdig_keep fall.2, fun h => absurd h hr14,
         args_of_prepClob hargs fall.1, htp_keep fall.2⟩, fall.2⟩)).mono
      (by unfold rowK; split_ifs <;> omega) (by omega) fun _ _ h => h

end Entry

end RvsPrep

theorem prepare_run {im : Image} (h : CodeAt im 0x5614 prepareCode)
    (ho : CodeAt im 0x2460 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hash_merge_m)
    (hc1 : CodeAt im 0x23e4 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hout_node_c1) : RowRun im :=
  RvsPrep.prepare_main ⟨h, ho, hc1⟩

end ShrincsGolfCandidate.S2769.Machine.Mid.Sign

