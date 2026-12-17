-- Modified 2026-12-17 (Yukon, link W2b): verifier fold indices and dictionary decoded from a packed tape at start-up, after ty-perbole's PR 1006 (submission d31e404c); base Yukon link W2a on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link V2): one shared verifier path route with a three-parameter decoder (path code 204 -> 142 words; helpers, fold and boot down 0xf8), after ty-perbole's PR 1006 (submission d31e404c); base Yukon link V1 on U3 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link V1): verifier fold rolled into counted pair/mask loops (829 -> 214 words), after ty-perbole's PR 1006 (submission d31e404c); base Yukon link U3 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U3): sign boot row/emit routine (15 words) moved into never-executed sign padding at 0x2414; base Yukon link U2 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U2 = our T1): verifier row-call block as counted loops; base Yukon link U1 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U1 = our T3): signer row-call block as counted loops; orphan LzTape.lean removed; base Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, signer tail as a third unpack pass): signer 30,537 bytes, total 52,486 bytes, cycle bound 62,813,223,472.
-- Modified 2026-12-17 (Yukon, verifier rank tables generated at start-up): verifier 14,568 bytes, total 52,553 bytes.
-- Modified 2026-12-17 (Yukon, rank tables generated at start-up on PR 993): signer 30,604 bytes, total 53,865 bytes, cycle bound 62,813,212,331.
-- Modified 2026-12-17 (Yukon, keygen of PR 998 on the two-pass start-up): key generator 1,752 words + 373 bytes from RKursatV's PR 998; A = 55,001.
-- Modified 2026-12-17 (Yukon, two unpack passes on PR 993): signer 31,740 bytes, total 55,896 bytes, cycle bound 62,813,241,687.
-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the signer packer is 12 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the signer packer is 22 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, packed path quads): the signer packer is 84 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): the signer header is 80 words shorter; the packer address, lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, shared route tails): the signer packer is 96 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier is 50 words shorter (15,880 bytes); total 58,268 bytes.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier is 164 words shorter (16,080 bytes); total 58,468 bytes.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- PiHiker, 2026-12-16. The key generator reconstructs its book and fold descriptors in place.
-- PiHiker, 2026-12-16. Expand the signer prefix in place before the existing data loader.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Link the signer tail contiguously from reread through pack and prove the relocated transitions. Tighten the window after the twins routine and relink the out-of-line blocks. Close the unused search, retry and grid reservations. Share the exhaustion jump and link the refill exit directly to the route entry. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size.
import ShrincsGolfCandidate.Match.Machine.RvsTwins
import ShrincsGolfCandidate.Match.Machine.RvsPaths
import ShrincsGolfCandidate.Match.Machine.RvsChains
import ShrincsGolfCandidate.Match.Machine.RvsHeader
import ShrincsGolfCandidate.Match.Machine.RvsSearch
import ShrincsGolfCandidate.Match.Machine.RvsRead
import ShrincsGolfCandidate.Match.Machine.RvsFOpen
import ShrincsGolfCandidate.Match.Machine.RvsRange
import ShrincsGolfCandidate.Match.Machine.RvsBounds
import ShrincsGolfCandidate.Match.Machine.RvsFields
import ShrincsGolfCandidate.Match.Machine.VerifyOk

/-! Composition for the scheduled signer. The three program proofs share
one image family. The sign branch needs proofs for each linked helper. -/
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final.Blocks
open ShrincsGolf OracleComp OracleSpec
set_option maxRecDepth 8000

variable (b : Blocks)

open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure)

/-- The two query lists agree in order, including repeated calls on a win
and every rejected offer. This follows before any cost comparison. -/
private theorem trace_eq {β : Type} {R : Riscv.Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Riscv.Execution} {ideal : OracleComp HashSpec β}
    (sim : ExecSim R exec ideal) (h : Hash) : asked h exec = asked h ideal := by
  induction sim with
  | pure _ => rfl
  | @query_bind _ q f g _ ih =>
    change q :: asked h (f (h q)) = q :: asked h (g (h q))
    rw [ih (h q)]

theorem sign_trace (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    asked h ((Top.sub69 layout69 (Keygen.images69 b.parts.image)).run .sign input) =
      asked h (Top.idealProgramS searchP (Bud.againU fullUP) .sign input) := by
  obtain ⟨sk,msg⟩ := input
  unfold Submission.run
  rw [asked_bind,asked_pure,List.append_nil]
  exact trace_eq (b.simulation proof (imgs := Keygen.images69 b.parts.image) rfl sk msg) h

/-- All exits, including rejection 26 and exhaustion, execute HALT. A
failure in the ideal program returns status one on the real machine. -/
theorem sign_halt (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    let imgs := Keygen.images69 b.parts.image
    let e := evalWithAnswerFn h (Riscv.execute (imgs .sign) CYCLE_LIMIT
      (initialState (Top.sub69 layout69 imgs) .sign input))
    let out := evalWithAnswerFn h (Top.idealProgramS searchP (Bud.againU fullUP) .sign input)
    Loop.Done (imgs .sign) e.state out ∧ e.exit = (if out.isSome then .success else .failure) := by
  obtain ⟨sk,msg⟩ := input
  exact ((b.simulation proof (imgs := Keygen.images69 b.parts.image) rfl sk msg).eval h).2

theorem sign_byteSize : (Keygen.images69 b.parts.image .sign).byteSize = 30309 :=
  b.size

theorem sign_cycles (proof : b.Proofs) (h : Hash) (input : ShrincsGolf.Input Red.Sizes69 .sign) :
    (evalWithAnswerFn h
      ((Top.sub69 layout69 (Keygen.images69 b.parts.image)).run .sign input)).cycles ≤ 62813223506 :=
  (b.simulation proof (imgs := Keygen.images69 b.parts.image) rfl).cycles_le h input

theorem admission : (Top.sub69 layout69 (Keygen.images69 b.parts.image)).Admission := by
  refine ⟨show Red.Sizes69.Valid by decide, ?_⟩
  intro pr
  cases pr with
  | keygen => exact Keygen.keygen_valid
  | sign => exact b.parts.valid (Signer.parts_fit b.length b.limit)
  | verify => exact Survive.verify_valid

theorem sign_all (proof : b.Proofs) : Top.ProgOkP layout69 (Keygen.images69 b.parts.image) .sign :=
  b.sign_ok proof rfl

theorem programs_ok (proof : b.Proofs) : ∀ pr, Top.ProgOkP layout69 (Keygen.images69 b.parts.image) pr
  | .keygen => Keygen.keygen_ok b.parts.image
  | .sign => b.sign_all proof
  | .verify => verify_ok rfl

theorem termination (proof : b.Proofs) :
    (Top.sub69 layout69 (Keygen.images69 b.parts.image)).Termination :=
  fun h p i => (b.programs_ok proof p h i).2.2.2

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final.Blocks

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 8000

open ShrincsGolf RiscvZkvm.Rv64 OracleComp OracleSpec Scheme Bud
open ShrincsGolfCandidate.S2795 (skSeedOf)
open ShrincsGolfCandidate.S2795.Machine.RodInit (seed_lo seed_hi)
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1000000 in
/-- This prefix has no run assumptions on the four open slots. A miss
includes marking the ban and restoring the loop or reaching the last HALT.
A hit stops before the twin test, even when the ideal answer is none. -/
theorem Blocks.search_or_retry (b : Blocks) (hs : b.search = searchCode)
    {sk : SecretKey} {msg : Message} {top : Scheme.Top} {x : BitVec 256}
    {fuel i j : Nat} {gd : GoodDigest} {c : PrefixCache} {w2 w1 w0 : Selected}
    {a2 a1 a0 : Active} {s : MachineState} (cap : j ≤ REJ_CAP)
    (input : Row.Input b.parts gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 s) :
    SimRun b.parts.image s
      (ftsRoundsM (skSeedOf sk) gd ROUNDS [] >>= fun o => query gd o (carry0 gd w0))
      396932383 fun t y cost =>
        cost.cycles + SFit.sortBelow false (ftsShape gd.pos.uLog) ≤ 508495133 ∧
        ((y = none ∧ (if j+1 > REJ_CAP then Loop.Done b.parts.image t none else
            t.pc = 0x45cc ∧ Live b.parts t sk msg top x fuel i (j+1) (c.mark gd.pos 0))) ∨
          (Retained b.parts gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t ∧
            ∃ a d m n ans, Candidate gd.pos.uLog t a d m n ∧ y = chosen a d m n ans ∧
              WDigs t ((decodeHWotsTarget 0 (carry0 gd w0) ans).getD []) (htL 0))) := by
  obtain ⟨resume,l,_⟩ := b.linked_control
  have fit : b.parts.Fits := Signer.parts_fit b.length b.limit
  have inp := input.saved.inp
  have sd : SkSeedInMem s (skSeedOf sk) :=
    ⟨(inp.2.1 2 (by decide)).trans (seed_lo sk),(inp.2.1 3 (by decide)).trans (seed_hi sk)⟩
  have call := FtsSignP.rounds_run l.controller (FtsSignP.owner_run l.owner)
    (FtsSignP.prepare_run l.prepare) input.pc (b.parts.data_at fit inp.1).2.1 input.digest sd
  refine FtsSignP.passBind call (m₂ := 300161051) ?_ (by decide)
  rintro t o k ⟨out,_,cy⟩
  obtain ⟨z,n,hn,st,iz,ready,packet⟩ := enter_run fit l.init l.grid l.jump l.walk
    (retain fit input out) out
  have bound : carry0 gd w0 < htCarryT 0 := Nat.mod_lt _ (by decide)
  have hc := l.search
  rw [hs] at hc
  have trial := search_run hc (reader fit) l.walk l.route (guard_blocks fit).1
    ready bound packet.fix packet.count packet.skip
  refine SimRun.then_steps_var (M := 44) ((SimRun.steps_then st trial).conseq
    (show n+300000000 ≤ 300161007 by omega) (fun _ _ _ h _ => h)) ?_
  rintro v y _ ⟨bill,⟨price,frame,exit⟩,_,rfl⟩ _
  have iv := iz.keep fit (t := v) (by intro q hq; apply frame; simp [searchWrites]; omega)
    (FtsSignP.dig_frame frame (by intro q ha hb hd; simp [searchWrites]; omega) iz.digest)
  rcases exit with ⟨pc,rfl⟩ | hit
  · obtain ⟨u,jump,pc',_,iu⟩ := retry_run fit l.retry iv pc
    obtain ⟨r,m,hm,restore,done⟩ := Resume.failure_run fit resume (by decide : 0 < 4)
      pc' cap iu.saved iu.pending
    exact ⟨_,_,r,by omega,jump.trans restore,by simp only [ExecCost.add]; omega,
      Or.inl ⟨rfl,done⟩⟩
  · exact ⟨0,0,v,by decide,Steps.refl _,by simp only [ExecCost.add]; omega,Or.inr ⟨iv,hit⟩⟩

/- The remaining four slots have fixed entry PCs. Their size bounds
suffice for placement and admission, independently of the run proofs. -/
variable (twins : {xs : List (BitVec 32) // xs.length ≤ 112})
  (paths : {xs : List (BitVec 32) // xs.length ≤ 89})
  (chains : {xs : List (BitVec 32) // xs.length ≤ 92})
  (header : {xs : List (BitVec 32) // xs.length ≤ 278})

def assemble : Blocks :=
  ⟨searchCode, twins.val, rereadCode, fOpenCode, paths.val, chains.val, header.val,
    search_fits, twins.property, reread_fits, fOpen_fits, paths.property, chains.property,
    header.property⟩

theorem assemble_proofs
    (sort : ∀ {im : Image}, CodeAt im 0x6818 twins.val → TwinsSpec im)
    (path : ∀ {im : Image}, CodeAt im 0x6a48 paths.val → PathsSpec im)
    (chain : ∀ {im : Image}, CodeAt im 0x6bac chains.val → ChainsSpec im)
    (head : ∀ {im : Image}, CodeAt im 0x6d1c header.val → HeaderSpec im) :
    (assemble twins paths chains header).Proofs :=
  ⟨@search_run, @sort, @reread_run, @fOpen_run, @path, @chain, @head,
    @opening_bounds, @fields, @owner_range⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf Riscv OracleComp OracleSpec Loop.Row.Final
set_option maxRecDepth 8000

/-- Each slot is padded to the next entry point by the linker. -/
def signer : Blocks :=
  assemble ⟨twinsCode, twins_fits⟩ ⟨pathsCode, paths_fits⟩
    ⟨chainsCode, chains_fits⟩ ⟨headerCode, header_fits⟩

theorem signer_proofs : signer.Proofs :=
  assemble_proofs ⟨twinsCode, twins_fits⟩ ⟨pathsCode, paths_fits⟩
    ⟨chainsCode, chains_fits⟩ ⟨headerCode, header_fits⟩
    @twins_run @paths_run @chains_run @header_run

def signImage : Image := signer.parts.image
def images69 : Program → Image := Keygen.images69 signImage
def submission69 : Submission := Top.sub69 layout69 images69

theorem images69_keygen : images69 .keygen = Keygen.program Keygen.continuation := rfl
theorem images69_sign : images69 .sign = signImage := rfl
theorem images69_verify : images69 .verify = verifyImage := rfl
theorem keygen_byteSize : (images69 .keygen).byteSize = 7381 := Keygen.keygen_byteSize signImage
theorem sign_byteSize : (images69 .sign).byteSize = 30309 := signer.sign_byteSize
theorem algorithm_bytes :
    (images69 .keygen).byteSize + (images69 .sign).byteSize + (images69 .verify).byteSize =
      48794 :=
  by rw [keygen_byteSize, sign_byteSize, images69_verify, verify_byteSize]

theorem admission69 : submission69.Admission := signer.admission

theorem sign_ok : Signer.Simulation images69 := signer.simulation signer_proofs rfl
theorem sign_all : Top.ProgOkP layout69 images69 .sign := sign_ok.ok

theorem programs_ok : ∀ p, Top.ProgOkP layout69 images69 p := signer.programs_ok signer_proofs

theorem sign_cycles (h : Hash) (input : Input Red.Sizes69 .sign) :
    (evalWithAnswerFn h (submission69.run .sign input)).cycles ≤ 62813223506 :=
  signer.sign_cycles signer_proofs h input

theorem sign_trace (h : Hash) (input : Input Red.Sizes69 .sign) :
    S2795.Red.asked h (submission69.run .sign input) =
      S2795.Red.asked h (Top.idealProgramS searchP (Bud.againU fullUP) .sign input) :=
  signer.sign_trace signer_proofs h input

theorem sign_halt (h : Hash) (input : Input Red.Sizes69 .sign) :
    let e := evalWithAnswerFn h (execute signImage CYCLE_LIMIT (initialState submission69 .sign input))
    let out := evalWithAnswerFn h (Top.idealProgramS searchP (Bud.againU fullUP) .sign input)
    Loop.Done signImage e.state out ∧ e.exit = (if out.isSome then .success else .failure) :=
  signer.sign_halt signer_proofs h input

end ShrincsGolfCandidate.S2769.Machine.Survive
