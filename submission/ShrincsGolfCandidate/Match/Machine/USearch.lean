-- Modified 2026-12-22 (Yukon, MG: one `sgS` for the walk's packet+hash and F2's; ours): `cashWords` 127..137 hold `routePrepTail`; `signWb` word 57 re-encoded; `At.shared` and the search runs take `sgS`.
-- Modified 2026-12-22 (Yukon, ASK: the route's ask copy (0x2d30) jumps to the walk's (0x331c), whose put entry it shares; prepareCode words 207..217 moved into the freed words; ours): `cashWords` 124..137 hold `routeAskStub` and `routePrepTail`; `signWb` word 57 re-encoded (j 0x5620).
-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.signBank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours)
-- Modified 2026-12-21 (Yukon, P4a / S-CASH-WALK: shared Walk pairCode and eighth/quarter/halfCode inside cashWords; CODE_run_chain and ownerNl4 moved into freed cashWords hole and bEXJ dropped; ours): updated 306-word `cashWords`.
-- Modified 2026-12-21 (Yukon, P2a / S4a: shared sparse-tree layer driver front and scatter; twins tail, walk block and twins[0..19] moved to 0x3888; idea: RKursatV, submission 89350212): jumps at 0x26cc (-> 0x3888) and 0x2ffc (-> 0x38cc) re-encoded.
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18): the walk at 0x31dc is `C18.sgWalk` (a `WalkW`, x1 = 0x3388); both searches enter at its word 106 (0x3384, x1 = 0x3388, then the top's bucket clear at 0x31b0 and `Setup.topCode`); the lower search's old clear/setup words at 0x26d4 hold the stub and the trampolines (`c18Words`); `Shared.reenter` through 0x20f4 and `sgTr2`.
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, T1: the signer's twins tail moves into the 3 pad words of the setup/carry slot at 0x6238; idea: Sikloon-btc, submission dc66725b): `freeCode`'s last word (0x26cc) jumps to the twins tail at 0x6238.
-- Modified 2026-12-19 (Yukon, S-Wb: the signer's walk words freed by S-Wa are cashed: the grid block, Lz.bT and Lz.rtCode move into the hole at 0x27dc, the twins slide down, the image end moves down 312 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Wa: the signer's plain and absorbing walks merged behind one gate word; ours, after the key generator's v7)
-- Modified 2026-12-19 (Yukon, S-La: the signer's leaf chain calls rolled into one loop; ours)
-- Modified 2026-12-19 (Yukon, RN: the guard chain calls ownerCode's `CODE_hout_node_c1` at 0x6144; its old copy at 0x23e4 holds the books generator's start (`Lz.bH`); idea: RKursatV, submission 0ba8e4cd (#12); routine survey: unit P1): the lower search carries `Guard.PreBlocks`; the twins free word at 0x2678 (`Lz.bEnd`'s back jump) goes to the layer head at 0x23ec.
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): twins free word at 0x2678 (`Lz.bEnd`'s back jump) goes to the layer head at 0x6998.
-- Modified 2026-12-19 (Yukon, R-w1: the twins pick moves into the twins free words at 0x2680; idea: Yukon K5, hole: unit W): `freeCode` words 23..42 (0x2680) hold the twins' `Guard.pickCode` and `j 0x6984`.
-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): the top copy's last 12 program words hold the signer's rank words 9..20 (`ranksTailWords`, `At.ranksTail`).
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): the top copy at 0x318c jumps to `Setup.program` (`topBody`, `top_entry_s`); `callCode` dispatches on sp and ends in `callRest` at 0x3190 (`call_test`, `call_run`, `call_top`); the paths head sits at 0x319c (`At.pathHead`); the lower call takes 15 steps.
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): the walk's exit slots jump to D0/D8 (`exhausted` = `Retry.slotCode`); `top_route` routes the top search through them.
-- Modified 2026-12-18 (Yukon, R-a: one CODE_sort, the calls go to the selector's copy at 0x3560; idea: iwantaname21, submission b2b61243): the search loop calls the selector's `CODE_sort` at 0x3560; `Installed`/`SearchAt`/`Lower.At` take the sort address `sp` (layouts: `fallbackSort offerPre`, runs: 0x3560).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.KeygenTopOk
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.C18Walk


namespace ShrincsGolfCandidate.S2769.Machine.Sr.Packed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

def hopCode2 : List (BitVec 32) := [0xa58ff06f#32]
def dispCode2 : List (BitVec 32) := [0x00f91337#32,0x70616663#32,0x3690006f#32]

shrincs_block hopB2 := symRun {} hopCode2 0x3414#64 1
shrincs_block dispTest2 := symRun {} (dispCode2.take 2) 0x266c#64 2
shrincs_block dispBack2 := symRun {} (dispCode2.drop 2) 0x2674#64 1

theorem hop_run2 {im : Image} {s : MachineState} (hc : CodeAt im 0x3414 hopCode2) (hp : s.pc = 0x3414) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = 0x266c ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound hopB2 hc s hp trivial,rfl,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem disp_test2 {im : Image} {s : MachineState} (hc : CodeAt im 0x266c dispCode2) (hp : s.pc = 0x266c) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if (s.getReg .x2).ult 0xf91000#64 then 0x2d7c else 0x2674) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im 0x266c (dispCode2.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_sound dispTest2 c s hp trivial,?_,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  change (if (s.getReg .x2).ult 0xf91000#64 then 11644#64 else 9844#64) = _
  cases (s.getReg .x2).ult 0xf91000#64 <;> rfl

theorem loop_back_disp2 {im : Image} (hop : CodeAt im 0x3414 hopCode2) (disp : CodeAt im 0x266c dispCode2) :
    LoopBack im 0x31dc := by
  intro s hp sp
  obtain ⟨u,ru,pu,gu,mu⟩ := hop_run2 hop (s := s) (by rw [hp]; rfl)
  obtain ⟨v,rv,pv,gv,mv⟩ := disp_test2 disp pu
  have nl : ¬ (u.getReg .x2).ult 0xf91000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  rw [if_neg nl] at pv
  have c : CodeAt im 0x2674 (dispCode2.drop 2) := CodeAt.sub disp 2 1 (by decide)
  have rw' := symRun_sound dispBack2 c v pv trivial
  refine ⟨_,4,le_rfl,(ru.trans rv).trans rw',rfl,?_,?_⟩
  · have gw : RegsPreserved [] v (dispBack2.res.toState v) := SymState.regsPreserved rfl v _
    exact fun r hr => (gw r (by simp)).trans ((gv r hr).trans (gu r (by simp)))
  · exact fun a => ((SymState.memEq_of_nil rfl v _) a).trans ((mv a).trans (mu a))

theorem disp_grid2 {im : Image} {s : MachineState} (hop : CodeAt im 0x3414 hopCode2) (disp : CodeAt im 0x266c dispCode2)
    (hp : s.pc = 0x3414) (sp : (s.getReg .x2).toNat < 0xf91000) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x2d7c ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,ru,pu,gu,mu⟩ := hop_run2 hop hp
  obtain ⟨v,rv,pv,gv,mv⟩ := disp_test2 disp pu
  have lt : (u.getReg .x2).ult 0xf91000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  rw [if_pos lt] at pv
  exact ⟨v,ru.trans rv,pv,fun r hr => (gv r hr).trans (gu r (by simp)),fun a => (mv a).trans (mu a)⟩

end ShrincsGolfCandidate.S2769.Machine.Sr.Packed

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Twins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.MemPreds
open Survive.Link Packed ShrincsGolfCandidate.S2769.Scheme

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def freeCode : List (BitVec 32) := [
  0x0117de93#32,0x1ffefe93#32,0x4dd2b023#32,0x0102be83#32,0x1ffefe93#32,
  0x4dd2b423#32,0x75d0106f#32,0x0ff00393#32,0x01a7d313#32,0x00001e37#32,
  0x491e0e13#32,0x03c35333#32,0x02737333#32,0x10683023#32,0xefdff06f#32,
  0x00b00713#32,0xdbcfff6f#32,0x0310206f#32,0x00f91337#32,0x70616663#32,
  0x3690006f#32,0x00000013#32,0x00000013#32,0x00a403b7#32,0x00a41e93#32,
  0x01d383b3#32,0x00531e93#32,0x01d383b3#32,0x00010eb7#32,0x01d50eb3#32,
  0x000e3603#32,0x008e3683#32,0x0003b283#32,0x0083bf03#32,0x0103bf83#32,
  0x0183b383#32,0x005eb023#32,0x01eeb423#32,0x01feb823#32,0x00c53023#32,
  0x00d53423#32,0x00753823#32,0x1bc0106f#32]

def code : List (BitVec 32) := Sr.TopE.Select.dfailCode ++ (Sr.TopE.Select.d2Code ++ freeCode)

shrincs_block binit := symRun { noAlias := true } ((Sr.TopE.Select.body.drop 1).take 6) 0x342c#64 6

structure Installed (im : Image) (sp : Word) : Prop where
  enter : CodeAt im twinPC [0x0b80106f#32]
  body : CodeAt im 0x260c code
  sort : CodeAt im sp CODE_sort

def initReturn : List (BitVec 32) := [0x07edb823#32, 0x07fdbc23#32, 0x00008067#32]

structure Sel (im : Image) : Prop where
  initSite : CodeAt im 0x38d4 initReturn
  link : Sr.TopE.Select.Link im 0x3428
  ret : CodeAt im 0x34f8 Sr.TopE.Select.retCode
  fail : CodeAt im 0x34fc Sr.TopE.Select.failCode

section
variable (resume batch : List (BitVec 32)) (main fail : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

def signer := Left.marked resume batch main fail 0x0b80106f (code ++ rest) extra

theorem size (space : resume.length+batch.length = 53) :
    (signer resume batch main fail rest extra).byteSize =
      132256 + 4*rest.length + extra.length := by
  rw [signer,Left.marked_size _ _ _ _ _ _ _ space,List.length_append,
    show code.length = 49 from rfl]; omega

theorem valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 132256 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (signer resume batch main fail rest extra).Valid ⟨2753⟩ layout69 := by
  apply Left.marked_valid _ _ _ _ _ _ _ space he ha
  rw [List.length_append,show code.length = 49 from rfl]; omega

theorem linked (space : resume.length+batch.length = 53) (hb : 939+rest.length < 2^32) :
    let im := signer resume batch main fail rest extra
    Installed im (fallbackSort offerPre) ∧ Left.Marked im ∧ (∀ {cl : Prop}, cl → Linked im cl) ∧ Guard.PreBlocks im ∧ CodeAt im 0x2414 Guard.pickCode ∧
    CodeAt im startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 rest := by
  have len : (code ++ rest).length = 49+rest.length := List.length_append
  obtain ⟨h,retry,guard,pick,enter,stop,win,c⟩ :=
    Left.marked_linked resume batch main fail 0x0b80106f (code ++ rest) extra space (by omega)
  refine ⟨⟨win,?_,h.sorter⟩,h,retry,guard,pick,enter,stop,?_⟩
  · have a := CodeAt.sub c 0 49 (by omega)
    rw [List.drop_zero,← show code.length = 49 from rfl,List.take_left] at a
    exact a
  · have a := CodeAt.sub c 49 rest.length (by omega)
    rw [show (code ++ rest).drop 49 = rest from rfl,List.take_length] at a
    exact a
end

abbrev W := BitVec.ofNat 64
def cell (i : Nat) := 0x60000+32*i
def Index (s : MachineState) (i j : Nat) := s.getMem (W (cell i+24)) = W (j+1)

structure At (s : MachineState) (i : Nat) : Prop where
  id : s.getReg .x8 = W i
  table : s.getReg .x18 = 0x40000
  heap : s.getReg .x19 = 0x60000
  flag : s.getReg .x26 = 1
  low : (s.getReg .x2).toNat < 0xfa0000

variable {im : Image} {s t u : MachineState} {i j eb n : Nat}

theorem At.sel (a : At s i) : Sr.TopE.Select.At s i := ⟨a.id,a.table,a.heap⟩

theorem At.of_sel (a : Sr.TopE.Select.At t i) (f : t.getReg .x26 = s.getReg .x26)
    (sp : t.getReg .x2 = s.getReg .x2) (b : At s j) : At t i :=
  ⟨a.id,a.table,a.heap,f.trans b.flag,by rw [sp]; exact b.low⟩

theorem visit (hs : Sel im) (pc : s.pc = 0x3444) (a : At s i) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = 0x3454 ∧ RegsPreserved [.x9,.x20] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr i) ∧
      t.getReg .x20 = W (cell i) := by
  obtain ⟨t,r,p,g,m,x,y⟩ := Sr.TopE.Select.visit hs.link (base := 0x3428) (by rw [pc]; rfl) a.sel
  exact ⟨t,r,p.trans rfl,g,m,x,y⟩

theorem load (hs : Sel im) (pc : s.pc = 0x3454)
    (row : s.getReg .x9 = W (stateAddr i)) (hi : i < 2048)
    (addr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) (flag : s.getReg .x26 = 1) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = 0x345c ∧
      RegsPreserved [.x21] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x21 = W eb := by
  obtain ⟨t,r,p,g,m,x⟩ := Sr.TopE.Select.load hs.link (base := 0x3428) (by rw [pc]; rfl) (Or.inr flag) row hi addr
  rw [flag,if_neg (show (1 : Word) ≠ 0 by decide)] at p
  exact ⟨t,r,p.trans rfl,g,m,x⟩

theorem call (hs : Sel im) (pc : s.pc = 0x345c)
    (row : s.getReg .x9 = W (stateAddr i)) (hi : i < 2048)
    (cnt : countAt s (stateAddr i) = n) (addr : s.getReg .x21 = W eb) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x3500 ∧
      RegsPreserved [.x1,.x10,.x11,.x13,.x17,.x25] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x1 &&& ~~~1#64 = 0x3474 ∧
      t.getReg .x25 = W n ∧ t.getReg .x10 = 0xeda000 ∧ t.getReg .x11 = 0xef2000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 := by
  obtain ⟨t,r,p,g,m,ra,len,ta,tc,e,f⟩ :=
    Sr.TopE.Select.call hs.link (base := 0x3428) (by rw [pc]; rfl) row hi cnt addr
  exact ⟨t,r,p.trans rfl,g,m,ra.trans rfl,len,ta,tc,e,f⟩

theorem test (hs : Sel im) (hc : Installed im 0x3500) (pc : s.pc = 0x3474)
    (low : (s.getReg .x2).toNat < 0xfa0000) :
    ∃ t k, k ≤ (if s.getReg .x17 = 0 then 1 else 4) ∧ Steps im s k k t ∧
      t.pc = (if s.getReg .x17 = 0 then 0x3478 else stopPC) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u,r,p,g,m⟩ := Sr.TopE.Select.test hs.link (base := 0x3428) (by rw [pc]; rfl)
  by_cases h : s.getReg .x17 = 0
  · rw [if_pos h] at p
    exact ⟨u,1,by rw [if_pos h],r,by rw [if_pos h]; exact p.trans rfl,fun q _ => g q,m⟩
  · rw [if_neg h] at p
    have lu : (u.getReg .x2).toNat < 0xfa0000 := by rw [g]; exact low
    obtain ⟨t,rt,pt,gt,mt⟩ := Sr.TopE.Select.fail_lo hs.fail (CodeAt.sub hc.body 0 3 (by decide))
      (p.trans rfl) lu
    exact ⟨t,4,by rw [if_neg h],r.trans rt,by rw [if_neg h]; exact pt,
      fun q hq => (gt q hq).trans (g q),fun a => (mt a).trans (m a)⟩

def Written (s : MachineState) (i j : Nat) (v : Node) :=
  NodeAt s (W (cell i)) v ∧ s.getMem (W (cell i+24)) = W j

theorem unpackWrite (hs : Sel im) (pc : s.pc = 0x3478) (hi : i < 2048)
    (p : s.getReg .x20 = W (cell i)) (b : s.getReg .x21 = W eb) (sel : Index s i j)
    (al : eb%8 = 0) (bound : eb+24*(j+1) ≤ MEMORY_BYTES) {e : PEnt} (rec' : EntAt s eb j e) :
    ∃ t, Steps im s 19 19 t ∧ t.pc = (if e.ri = 0 then 0x3498 else 0x3480) ∧
      RegsPreserved [.x1,.x6,.x7,.x13,.x14,.x15,.x16] s t ∧
      MemEqOutside [(cell i,cell i+32)] s t ∧ Written t i j e.v ∧
      t.getReg .x15 = W e.li ∧ t.getReg .x16 = W e.ri := by
  obtain ⟨t,run,q,g,m,w,li,ri⟩ :=
    Sr.TopE.Select.unpackWrite hs.link (base := 0x3428) (by rw [pc]; rfl) hi p b sel al bound rec'
  refine ⟨t,run,?_,g,m,w,li,ri⟩
  rw [q]; split_ifs <;> rfl

theorem descend (hs : Sel im) (pc : s.pc = 0x3480) (a : At s i) (hi : i < 1024)
    {l r : Nat} (x : s.getReg .x15 = W (l+1)) (y : s.getReg .x16 = W (r+1)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x3444 ∧ At t (2*i) ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside [(cell (2*i)+24,cell (2*i)+32),(cell (2*i+1)+24,cell (2*i+1)+32)] s t ∧
      Index t (2*i) l ∧ Index t (2*i+1) r := by
  obtain ⟨t,run,q,at',sp,f,m,il,ir⟩ :=
    Sr.TopE.Select.descend hs.link (base := 0x3428) (by rw [pc]; rfl) a.sel hi x y
  exact ⟨t,run,q.trans rfl,At.of_sel at' f sp a,sp,m,il,ir⟩

theorem back (hs : Sel im) (pc : s.pc = 0x3498) {b : Nat} (hb : b < 2)
    (lo : 1 ≤ i) (hi : i < 1024) (a : At s (2*i+b)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = (if b = 0 then 0x3444 else 0x3498) ∧
      At t (if b = 0 then 2*i+1 else i) ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨t,run,q,at',sp,f,m⟩ :=
    Sr.TopE.Select.back hs.link (base := 0x3428) (by rw [pc]; rfl) hb lo hi a.sel
  refine ⟨t,run,?_,At.of_sel at' f sp a,sp,m⟩
  rw [q]; split_ifs <;> rfl

variable {d : WalkPlan} {s t u v : MachineState} {i j k : Nat} {tr : Tr} {st : PSt}
theorem extend_range {rs ss : List (Nat × Nat)} (h : MemEqOutside rs s t)
    (inc : ∀ x ∈ rs, ∃ y ∈ ss, y.1 ≤ x.1 ∧ x.2 ≤ y.2) : MemEqOutside ss s t := by
  intro p out
  apply h
  intro x hx
  obtain ⟨y,hy,a,b⟩ := inc x hx
  have := out y hy
  omega

def ranges (d : WalkPlan) :=
  [(0x60040,cell (2*d.width)),(0x700000,d.limit),(0xeda000,0xf0a000)]

def Slot (s t : MachineState) (i : Nat) := Eqr s t (cell i) (cell i+32)
def Slab (d : WalkPlan) (s t : MachineState) (i : Nat) :=
  Eqr s t (d.entry i) (d.entry i+24*d.capacity i)

structure Frame (d : WalkPlan) (i : Nat) (s t : MachineState) : Prop where
  sp : t.getReg .x2 = s.getReg .x2
  mem : MemEqOutside (ranges d) s t
  heap : ∀ j, j < 2048 → ¬ Sub i j → Slot s t j
  slab : ∀ j, 2 ≤ j → j < 2*d.width → ¬ Sub i j → Slab d s t j

theorem Frame.same (sp : t.getReg .x2 = s.getReg .x2) (m : ∀ p, t.getMem p = s.getMem p) :
    Frame d i s t := ⟨sp,fun p _ => m p,fun _ _ _ _ _ _ => m _,fun _ _ _ _ _ _ _ => m _⟩

theorem Frame.trans (a : Frame d i s t) (b : Frame d i t u) : Frame d i s u :=
  ⟨b.sp.trans a.sp,a.mem.trans b.mem,
    fun j h g p l r => (b.heap j h g p l r).trans (a.heap j h g p l r),
    fun j l h g p x y => (b.slab j l h g p x y).trans (a.slab j l h g p x y)⟩

theorem Frame.up {e : Nat} (a : Frame d (2*i+e) s t) (he : e < 2) : Frame d i s t :=
  ⟨a.sp,a.mem,fun j h g => a.heap j h fun x => g (x.upZ he),
    fun j l h g => a.slab j l h fun x => g (x.upZ he)⟩

theorem Frame.rows (a : Frame d i s t) : Eqr s t 0x40000 0x60000 := by
  intro p lo hi
  apply a.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp [ranges]; omega

def Other (d : WalkPlan) (i : Nat) (s t : MachineState) :=
  ∀ j, 2 ≤ j → j < 2*d.width → i ≠ j → Slab d s t j

theorem Frame.addRefs (a : Frame d i s t) (other : Other d i s t) (h : d.Valid) (il : 1 ≤ i) (ih : i < d.width)
    (sp : u.getReg .x2 = t.getReg .x2)
    (m : MemEqOutside [(cell (2*i)+24,cell (2*i)+32),(cell (2*i+1)+24,cell (2*i+1)+32)] t u) :
    Frame d i s u ∧ Other d i s u := by
  have bounds := d.bounds
  refine ⟨a.trans ?_,?_⟩

  refine ⟨sp,extend_range m ?_,?_,?_⟩
  · intro r hr
    refine ⟨(0x60040,cell (2*d.width)),by simp [ranges],?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> unfold cell <;> dsimp <;> omega
  · intro j hj g p l r
    have nl : j ≠ 2*i := fun eq => g (eq.symm ▸ (Sub.reflZ (2*i)).upZ (e := 0) (by decide))
    have nr : j ≠ 2*i+1 := fun eq => g (eq.symm ▸ (Sub.reflZ (2*i+1)).upZ (e := 1) (by decide))
    apply m
    unfold cell at *
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  all_goals
    intro j jl jh g p l r
    try refine Eq.trans ?_ (other j jl jh g p l r)
    have ml := (h.1 j jl jh).2.1
    have mh := WalkPlan.entry_room h jl jh
    have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [cell]; omega

theorem Frame.of_row (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (sp : t.getReg .x2 = s.getReg .x2)
    (m : MemEqOutside [(cell i,cell i+32),(d.entry i,d.entry i+24*d.capacity i),
      (0xeda000,0xf0a000)] s t) : Frame d i s t ∧ Other d i s t := by
  have bounds := d.bounds
  have low := (h.1 i il ih).2.1
  have high := WalkPlan.entry_room h il ih
  have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  refine ⟨⟨sp,extend_range m ?_,?_,?_⟩,?_⟩
  · simp only [ranges,List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
      implies_true,and_true,false_and,exists_false,or_false,cell]
    omega
  · intro j hj g p l r
    have ne : i ≠ j := by first | exact g | rintro rfl; exact g (Sub.reflZ _)
    apply m
    unfold cell at *
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  all_goals
    intro j jl jh g p l r
    have a := (h.1 j jl jh).2.1
    have b := WalkPlan.entry_room h jl jh
    have ne : i ≠ j := by first | exact g | rintro rfl; exact g (Sub.reflZ _)
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [cell]
    rcases lt_or_gt_of_ne ne with x|x
    · have := WalkPlan.slab_before h il x jh; omega
    · have := WalkPlan.slab_before h jl x ih; omega

structure Ready (d : WalkPlan) (orig s : MachineState) (i j : Nat) : Prop extends At s i where
  pc : s.pc = 0x3444
  idx : Index s i j
  rows : Eqr orig s 0x40000 0x60000
  slab : ∀ k, 2 ≤ k → k < 2*d.width → Sub i k → Slab d orig s k

theorem Slot.index (a : Slot s t i) (h : Index s i j) : Index t i j :=
  (a _ (by omega) (by omega)).trans h

theorem Written.move {x : Node} (w : Written s i j x) (a : Slot s t i) : Written t i j x := by
  obtain ⟨⟨l,r,h⟩,ix⟩ := w
  simp only [Written,NodeAt,W,bv_ofNat_add (cell i) 8,bv_ofNat_add (cell i) 16] at *
  exact ⟨⟨(a _ le_rfl (by omega)).trans l,(a _ (by omega) (by omega)).trans r,
    (a _ (by omega) (by omega)).trans h⟩,(a _ (by omega) (by omega)).trans ix⟩

def Placed (s : MachineState) : VT → Nat → Prop
  | .low x n _, i => i < 2048 ∧ Written s i n x
  | .up x l r _, i => i < 2048 ∧ (∃ j, Written s i j x) ∧ Placed s l (2*i) ∧ Placed s r (2*i+1)

theorem Placed.move {x : VT} (a : Placed s x i)
    (m : ∀ j, j < 2048 → Sub i j → Slot s t j) : Placed t x i := by
  induction x generalizing i with
  | low => exact ⟨a.1,a.2.move (m i a.1 (Sub.reflZ _))⟩
  | up _ _ _ _ hl hr =>
    obtain ⟨b,⟨j,w⟩,l,r⟩ := a
    exact ⟨b,⟨j,w.move (m i b (Sub.reflZ _))⟩,
      hl l fun k h g => m k h (g.upZ (e := 0) (by decide)),
      hr r fun k h g => m k h (g.upZ (e := 1) (by decide))⟩

theorem Placed.output {x : VT} (a : Placed s x i) : VTAt s 0x60000 x i := by
  have base (i : Nat) : (0x60000 : Word) + BitVec.ofNat 64 (32*i) = W (cell i) := ad8 _ _
  induction x generalizing i with
  | low =>
    rw [VTAt,base,show (0x60000 : Word) + BitVec.ofNat 64 (32*i+24) = W (cell i+24) by
      unfold cell W; rw [Nat.add_assoc]; exact ad8 _ _]
    exact a.2
  | up _ _ _ _ hl hr =>
    rw [VTAt,base]
    exact ⟨a.2.1.choose_spec.1,hl a.2.2.1,hr a.2.2.2⟩

variable {d : WalkPlan} {orig s t u : MachineState} {i j : Nat} {im : Image}

def edits (d : WalkPlan) (i : Nat) :=
  [(cell i,cell i+32),(d.entry i,d.entry i+24*d.capacity i),(0xeda000,0xf0a000)]

def RowExit (s : MachineState) (i j : Nat) (e : PEnt) :=
  Written s i j e.v ∧ At s i ∧ s.getReg .x15 = W e.li ∧ s.getReg .x16 = W e.ri ∧
  s.pc = (if e.ri = 0 then 0x3498 else 0x3480)

theorem row (hs : Sel im) (hc : Installed im 0x3500) (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (room : d.capacity i ≤ 10260) (a : Ready d orig s i j) {tip : Bool} {es : List PEnt}
    (saved : Saved orig (d.entry i) tip es) (cap : es.length ≤ d.capacity i)
    (cnt : countAt orig (stateAddr i) = es.length)
    (ptr : (extractWord32 (orig.getMem (W (stateAddr i+8))) 0).toNat = d.entry i)
    (sel : j < es.length) :
    ∃ t k, k ≤ SFit.sortCost (d.capacity i)+30 ∧ Steps im s k k t ∧ (Frame d i s t ∧ Other d i s t) ∧
      (if (es.map PEnt.v).Nodup then RowExit t i j (record tip j (es.getD j default))
        else t.pc = stopPC) := by
  classical
  have b := d.bounds
  have low := (h.1 i il ih).2.1
  have high := WalkPlan.entry_room h il ih
  have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  obtain ⟨v,rv,pv,gv,mv,base,slot⟩ := visit hs a.pc a.toAt
  have read (off : Nat) (le : off ≤ 24) : v.getMem (W (stateAddr i+off)) =
      orig.getMem (W (stateAddr i+off)) :=
    (mv _).trans (a.rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega))
  obtain ⟨v',rv',pv',gv',mv',addr⟩ := load hs pv base (by omega) (eb := d.entry i)
    (by rw [read 8 (by decide)]; exact ptr) ((gv _ (by decide)).trans a.flag)
  obtain ⟨w,rw',pw,gw,mw,ra,len,ta,tc,eb,flag⟩ := call hs pv' ((gv' _ (by decide)).trans base) (by omega)
    (n := es.length) (eb := d.entry i) (by unfold countAt; rw [mv',read 24 le_rfl]; exact cnt) addr
  have sw : Saved w (d.entry i) tip es := saved.frame (d := d) cap fun p l r =>
    (mw _).trans ((mv' _).trans ((mv _).trans (a.slab i il ih (Sub.reflZ i) p l r)))
  obtain ⟨x,n,bill,rx,⟨px,gx,mx⟩,testEq,clean⟩ := sort_one hc.sort sw cap
    (geometry h il ih cap (by omega)) pw len ta tc eb flag
  have px' : x.pc = 0x3474 := px.trans ra
  have hx2 : x.getReg .x2 = s.getReg .x2 :=
    (gx _ (by decide)).trans ((gw _ (by decide)).trans ((gv' _ (by decide)).trans (gv _ (by decide))))
  obtain ⟨y,k0,hk0,ry,py,gy,my⟩ := test hs hc px' (by rw [hx2]; exact a.low)
  have initial := (((rv.trans rv').trans rw').trans rx).trans ry
  have spend : MemEqOutside (edits d i) s y := by
    have wr : MemEqOutside (edits d i) w x := extend_range mx (by
      simp only [edits,List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
        implies_true,and_true,false_and,exists_false,or_false]; omega)
    exact fun p hp => (my p).trans ((wr p hp).trans ((mw p).trans ((mv' p).trans (mv p))))
  have sp := (gy .x2 (by decide)).trans hx2
  rw [if_congr testEq rfl rfl] at py hk0
  split
  next uniq =>
    rw [if_pos uniq] at py hk0
    have sx := clean (testEq.mpr uniq)
    have ent : EntAt x (d.entry i) j (record tip j (es.getD j default)) := by
      have e := sx.1 j (by simpa using sel)
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem sel] using e
    have p20 := (gy .x20 (by decide)).trans ((gx _ (by decide)).trans ((gw _ (by decide)).trans
      ((gv' _ (by decide)).trans slot)))
    have p21 := (gy .x21 (by decide)).trans ((gx _ (by decide)).trans ((gw _ (by decide)).trans addr))
    have idx : Index y i j := by
      unfold Index
      rw [my,mx,mw,mv',mv]
      · exact a.idx
      · rw [W,bv_ofNat_toNat_of_lt (by unfold cell; omega)]
        simp [cell]; omega
    have ent' := ent.congr (n := es.length) (t := y) (fun _ _ _ => my _) sel
    obtain ⟨t,r1,p1,g1,m1,done,li,ri⟩ := unpackWrite hs py (by omega) p20 p21 idx (h.1 i il ih).1
      (by unfold MEMORY_BYTES; omega) ent'
    have keep (q : Reg) (hq : q = .x2 ∨ q = .x8 ∨ q = .x18 ∨ q = .x19 ∨ q = .x26) :
        t.getReg q = s.getReg q := by
      rcases hq with rfl|rfl|rfl|rfl|rfl <;>
        exact (g1 _ (by decide)).trans ((gy _ (by decide)).trans
          ((gx _ (by decide)).trans ((gw _ (by decide)).trans ((gv' _ (by decide)).trans (gv _ (by decide))))))
    refine ⟨t,_,?_,initial.trans r1,
      Frame.of_row h il ih (keep _ (.inl rfl)) ?_,done,⟨(keep _ (by simp)).trans a.id,
        (keep _ (by simp)).trans a.table,(keep _ (by simp)).trans a.heap,(keep _ (by simp)).trans a.flag,
        by rw [keep _ (by simp)]; exact a.low⟩,li,ri,p1⟩
    · omega
    · exact fun p hp => (m1 p (fun r hr => hp r (by simp at hr; simp [hr]))).trans (spend p hp)
  next dup =>
    rw [if_neg dup] at py hk0
    exact ⟨y,_,by omega,initial,Frame.of_row h il ih sp spend,py⟩

variable {d : WalkPlan} {orig s t u : MachineState} {i j : Nat} {im : Image}

def nodes : Tr → Nat
  | .tip _ => 1
  | .join _ _ l r => nodes l + nodes r + 1

def price (tr : Tr) := SFit.sortTree false tr + 48*nodes tr

theorem node_bound {layer : Fin 4} {tr : Tr} {k x : Nat} (loc : Located layer tr i k x) :
    nodes tr + 1 ≤ 2^(k+1) := by
  induction tr generalizing i k x with
  | tip =>
    rw [nodes,pow_succ]
    have := Nat.two_pow_pos k
    omega
  | join m n l r hl hr =>
    obtain ⟨pos,_,a,b⟩ := loc.join
    have l' := hl a
    have r' := hr b
    rw [Nat.sub_add_cancel pos] at l' r'
    rw [nodes,pow_succ]
    omega

def Check (im : Image) (d : WalkPlan) (orig : MachineState) (tr : Tr) (i : Nat)
    (st : PSt) (j : Nat) :=
  ∀ s, Ready d orig s i j →
    ∃ t k, k ≤ price tr ∧ Steps im s k k t ∧ Frame d i s t ∧
      (if st.twins then t.pc = stopPC else
        t.pc = 0x3498 ∧ At t i ∧ Placed t (st.pick j) i)

theorem pair (hs : Sel im) {tl tr : Tr} {l r : PSt} {x y : Nat}
    (il : 1 ≤ i) (ih : i < d.width)
    (L : Check im d orig tl (2*i) l x) (R : Check im d orig tr (2*i+1) r y)
    (pc : s.pc = 0x3444) (a : At s (2*i)) (ix : Index s (2*i) x) (iy : Index s (2*i+1) y)
    (rows : Eqr orig s 0x40000 0x60000)
    (slab : ∀ k, 2 ≤ k → k < 2*d.width → Sub i k → i ≠ k → Slab d orig s k) :
    ∃ t k, k ≤ price tl + price tr + 12 ∧ Steps im s k k t ∧ Frame d i s t ∧ Slot s t i ∧
      (if l.twins || r.twins then t.pc = stopPC else
        t.pc = 0x3498 ∧ At t i ∧ Placed t (l.pick x) (2*i) ∧ Placed t (r.pick y) (2*i+1)) := by
  have b := d.bounds
  obtain ⟨v,n,bn,rn,fn,out⟩ := L s ⟨a,pc,ix,rows,fun k kl kh g =>
    slab k kl kh (g.upZ (e := 0) (by decide)) (by have := g.geZ; omega)⟩
  have sn := fn.heap i (by omega) (by intro sub; have := sub.geZ; omega)
  cases eq : l.twins
  · rw [eq,if_neg (by decide)] at out
    obtain ⟨u,ru,pu,au,su,mu⟩ := back hs out.1 (b := 0) (by decide) il (by omega) out.2.1
    have fu := fn.trans (Frame.same su mu)
    have sy := (fu.heap (2*i+1) (by omega) (fun g => Sub.neZ il g (Sub.reflZ _))).index iy
    have ready : Ready d orig u (2*i+1) y := by
      refine ⟨au,pu,sy,fun p a b => (fu.rows p a b).trans (rows p a b),?_⟩
      intro k kl kh g p lo hi
      have := g.geZ
      exact (fu.slab k kl kh (fun h => Sub.neZ il h g) p lo hi).trans
        (slab k kl kh (g.upZ (e := 1) (by decide)) (by omega) p lo hi)
    obtain ⟨w,m,bm,rm,fm,res⟩ := R u ready
    have f := (fu.up (e := 0) (by decide)).trans (fm.up (by decide))
    have sm : Slot s w i := fun p a b =>
      (fm.heap i (by omega) (by intro sub; have := sub.geZ; omega) p a b).trans
        ((mu _).trans (sn p a b))
    have both := (rn.trans ru).trans rm
    cases er : r.twins
    · rw [er,if_neg (by decide)] at res
      obtain ⟨t,rt,pt,at',st,mt⟩ := back hs res.1 (b := 1) (by decide) il (by omega) res.2.1
      refine ⟨t,_,by omega,both.trans rt,f.trans (Frame.same st mt),
        fun p l h => (mt _).trans (sm p l h),?_⟩
      simp only [Bool.false_or,Bool.false_eq_true,if_false]
      refine ⟨pt,at',out.2.2.move ?_,res.2.2.move fun _ _ _ _ _ _ => mt _⟩
      intro k kh g p lo hi
      exact (mt _).trans ((fm.heap k kh (Sub.neZ il g) p lo hi).trans (mu _))
    · rw [er,if_pos rfl] at res
      exact ⟨w,_,by omega,both,f,sm,res⟩
  · rw [eq,if_pos rfl] at out
    simpa only [Bool.true_or,if_true] using
      (show ∃ t k, k ≤ price tl + price tr + 12 ∧ Steps im s k k t ∧ Frame d i s t ∧ Slot s t i ∧
        t.pc = stopPC from ⟨v,n,by omega,rn,fn.up (e := 0) (by decide),sn,out⟩)

theorem check (hs : Sel im) (hc : Installed im 0x3500) (h : d.Valid) {ends : List (List Node)}
    (hd : d.Descriptors orig ends) {tr : Tr} {st : PSt} {k x : Nat}
    (rows : Rows d orig ends tr i k x) (data : Packed.TreeAt d orig tr i st)
    (ev : Even tr st) (idx : Indexed st) (room : Room tr) (il : 2 ≤ i)
    (sel : j < st.es.length) : Check im d orig tr i st j := by
  classical
  have b := d.bounds
  induction tr generalizing i j k x st with
  | tip n =>
    cases st with
    | join => exact data.elim
    | tip es =>
      intro s a
      obtain ⟨_,ih,cap,_⟩ := rows
      obtain ⟨t,q,bill,run,⟨frame,_⟩,res⟩ := row hs hc h il ih (cap.symm ▸ room.cap) a data.2
        (cap.symm ▸ ev) data.1 (hd.2 i il ih).2 sel
      rw [cap] at bill
      refine ⟨t,q,?_,run,frame,?_⟩
      · simp [price,SFit.sortTree,SFit.sortNode,nodes]; omega
      by_cases nd : (es.map PEnt.v).Nodup
      · rw [if_pos nd] at res
        simp only [PSt.twins,decide_eq_true nd,Bool.not_true,Bool.false_eq_true,if_false,PSt.pick]
        exact ⟨res.2.2.2.2,res.2.1,by omega,res.1⟩
      · rw [if_neg nd] at res
        simpa [PSt.twins,nd] using res
  | join m n l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es u v step qs =>
      intro s a
      obtain ⟨_,hi,cap,_,_,_,_,rl,rr⟩ := rows
      have ih : i < 2*d.width := by omega
      have limits : d.capacity i ≤ 10260 := cap.symm ▸ room.1
      obtain ⟨t,q,bill,run,⟨frame,other⟩,res⟩ := row hs hc h il ih limits a data.2.1
        (cap.symm ▸ ev.1) data.1 (hd.2 i il ih).2 sel
      rw [cap] at bill
      have cost : price (.join m n l r) = SFit.sortCost n + price l + price r + 48 := by
        simp [price,SFit.sortTree,SFit.sortNode,nodes]; omega
      by_cases nd : (es.map PEnt.v).Nodup
      · rw [if_pos nd] at res
        obtain ⟨wr,here,li,ri,pt⟩ := res
        let e := es.getD j default
        have ref := idx.2.1 e (getD_mem sel)
        obtain ⟨w,pre,pw,aw,sp,mem,xl,xr⟩ := descend hs (i := i) (l := e.li) (r := e.ri)
          (by simpa [record] using pt) here (by omega) li ri
        obtain ⟨fw,ow⟩ := frame.addRefs other h (by omega) hi sp mem
        have wri : Written w i j e.v := by
          apply wr.move
          intro p lo up
          apply mem
          unfold cell at *
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp; omega
        have lc := hl rl data.2.2.2.2.1 ev.2.2.2.1 idx.2.2.1 room.2.1 (by omega) ref.1
        have rc := hr rr data.2.2.2.2.2 ev.2.2.2.2 idx.2.2.2 room.2.2 (by omega) ref.2
        obtain ⟨z,k',budget,go,f,base,out⟩ := pair hs (i := i) (by omega) hi lc rc pw aw xl xr
          (fun p l r => (fw.rows p l r).trans (a.rows p l r))
          (fun j jl jh g ne p l r => (ow j jl jh ne p l r).trans (a.slab j jl jh g p l r))
        refine ⟨z,_,by omega,(run.trans pre).trans go,fw.trans f,?_⟩
        simp only [PSt.twins,decide_eq_true nd,Bool.not_true,Bool.false_or,PSt.pick]
        split at out <;> rename_i cond
        · rw [if_pos cond]; exact out
        · rw [if_neg cond]
          exact ⟨out.1,out.2.1,by omega,⟨j,wri.move base⟩,out.2.2⟩
      · refine ⟨t,q,by omega,run,frame,?_⟩
        rw [if_neg nd] at res
        simpa [PSt.twins,nd] using res

open OracleComp ShrincsGolfCandidate.S2769.Machine.Sr.Top

variable {im : Image} {s : MachineState} {J : Job}

theorem init (hs : Sel im) (hc : Installed im 0x3500) (pc : s.pc = twinPC) {x y : Nat}
    (xl : s.getReg .x24 = W (x+1)) (yr : s.getReg .x25 = W (y+1)) (low : (s.getReg .x2).toNat < 0xfa0000) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x3444 ∧ At t 2 ∧ Index t 2 x ∧ Index t 3 y ∧
      t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside [(0x60040,0x60080)] s t := by
  have j := jump hc.enter 0x10b8 rfl pc
  let v := s.setPC 0x342c
  have run := symRun_sound binit (CodeAt.sub hs.link.code 1 6 (by decide)) v rfl (by
    simp only [Result.obligs,binit.res,Oblig.all])
  refine ⟨_,j.trans run,rfl,⟨rfl,rfl,rfl,rfl,low⟩,?_,?_,rfl,?_⟩
  · exact xl
  · exact yr
  · intro p hp
    have le : p.toNat < 0x60040 ∨ 0x60080 ≤ p.toNat := hp _ (List.mem_cons_self ..)
    have a : p ≠ 0x60058#64 := by rintro rfl; revert le; decide
    have b : p ≠ 0x60078#64 := by rintro rfl; revert le; decide
    simp only [Result.toState,SymState.toState_getMem,binit.res,memEval,Addr.eval,E.eval]
    change (if p = 0x60078#64 then _ else if p = 0x60058#64 then _ else _) = _
    rw [if_neg b,if_neg a]; rfl

theorem success (hs : Sel im) (hc : Installed im 0x3500) (pc : s.pc = 0x3498) (a : At s 1) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have p := symRun_reloc Sr.TopE.Select.bdone rfl (CodeAt.sub hs.link.code 28 2 (by decide)) s
    (show s.pc = 0x3428+112 by rw [pc]; rfl) trivial
  let v := Sr.TopE.Select.bdone.res.st.toState s
    (Sr.TopE.Select.bdone.res.pc.eval s + ((0x3428+112)-4096#64))
  have pv : v.pc = 0x3428+1208 := by
    simp only [v,SymState.toState_pc,Sr.TopE.Select.bdone.res,E.eval,CmpOp.eval,a.id]
    exact bv_reloc_off 0x3428 112 5192 1208 rfl
  have hdp := symRun_reloc Sr.TopE.Select.broot rfl (by simpa using CodeAt.sub hs.link.dispSite 0 1 (by decide)) v pv trivial
  let v2 := Sr.TopE.Select.broot.res.st.toState v
    (Sr.TopE.Select.broot.res.pc.eval v + ((0x3428+1208)-4096#64))
  have pv2 : v2.pc = 0x3428+204 := by
    have v26 : v.getReg .x26 = 1#64 := a.flag
    simp only [v2,SymState.toState_pc,Sr.TopE.Select.broot.res,E.eval,CmpOp.eval,v26]
    exact bv_reloc_off 0x3428 1208 3092 204 rfl
  have q := symRun_reloc Sr.TopE.Select.bsuccess rfl (CodeAt.sub hs.link.code 51 1 (by decide)) v2 pv2 trivial
  let x := Sr.TopE.Select.bsuccess.res.st.toState v2
    (Sr.TopE.Select.bsuccess.res.pc.eval v2 + ((0x3428+204)-4096#64))
  have px : x.pc = 0x34f8 := bv_reloc_off 0x3428 204 4100 208 rfl
  obtain ⟨t,run,pt,g,m⟩ := Sr.TopE.Select.ret_lo hs.ret (CodeAt.sub hc.body 3 3 (by decide)) px
    (show (x.getReg .x2).toNat < 0xfa0000 from a.low)
  exact ⟨t,((p.trans hdp).trans q).trans run,pt,(g _ (by simp)).trans rfl,(g _ (by simp)).trans rfl,
    fun a => (m a).trans rfl⟩

private theorem offers {c : Ctx} {A : Judge} {k : Nat} {l r : PSt} (q : List (Nat × Nat))
    (n j : Nat) : PathInv (fun y => ∀ p a, y = .inl (some (p,a)) → p ∈ q)
      (offP c A k l r q n j) := by
  induction q generalizing n j with
  | nil => rw [offP]; intro p a eq; contradiction
  | cons p ps ih =>
    rw [offP]
    refine PathInv.bind (path_triv _) fun ans _ => ?_
    split
    · rintro _ _ eq; cases eq; exact List.mem_cons_self ..
    · split
      · intro _ _ eq; cases eq
      · exact PathInv.mono (ih _ _) fun y mem p a e => List.mem_cons_of_mem _ (mem p a e)

def FitsAnswer (tr : Tr) (y : Job.Answer) := ∀ p a, y = some (p,a) → FitPair tr p

theorem fit_full (c : Ctx) (A : Judge) (plain : Signer.Plain c) (tr : Tr) (k : Nat) :
    PathInv (FitsAnswer tr) (fullUP c A tr k) := by
  cases tr with
  | tip => rw [fullUP]; intro _ _ eq; contradiction
  | join m n l r =>
    have go (f n' j : Nat) (h : HalfP) (wl : Wf l h.l) (wr : Wf r h.r) (empty : h.q = []) :
        PathInv (FitsAnswer (.join m n l r)) (tryP c A m l r k f n' j h) := by
      induction f generalizing n' j h with
      | zero => rw [tryP]; intro _ _ eq; contradiction
      | succ f ih =>
        rw [tryP]
        have inv := fill_wf (b := m) (next_wf c plain l (k-1) 0) (next_wf c plain r (k-1) 1)
          (l.cap+r.cap) h h ⟨wl,wr,le_rfl,le_rfl,by simp [empty]⟩
        refine PathInv.bind inv ?_
        rintro ⟨ok,b⟩ hb
        dsimp only at hb ⊢
        split
        · refine PathInv.bind (offers _ _ _) ?_
          rintro ((_ | ⟨p,a⟩) | ⟨n2,j2⟩) mem
          · intro _ _ eq; contradiction
          · have hp := hb.q p (mem p a rfl)
            intro pair ans eq
            split at eq
            · contradiction
            · cases eq; exact ⟨hb.l.pick hp.1,hb.r.pick hp.2⟩
          · exact ih n2 j2 {b with q := []} hb.l hb.r rfl
        · intro _ _ eq; contradiction
    rw [fullUP]
    exact go _ _ _ _ (wf_init l) (wf_init r) rfl

variable {im : Image} {s : MachineState} {J : Job}

def ResultAt (J : Job) (t : MachineState) (y : Job.Answer) : Prop :=
  t.getReg .x2 = W J.F ∧
  match y with
  | none => t.pc = outPC ∧ t.getReg .x10 = 0
  | some (p,ans) => t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧ PairAt t 0x60000 (htShape J.d.layer) p ∧
      WDigs t ((Clipped.readTarget J.U.y J.U.cr ans).getD []) (htL J.U.y)

theorem allowance (v : J.Valid) :
    price J.l + price J.r + 26 ≤ SFit.sortBelow false (htShape J.d.layer) + 100000 := by
  have n := node_bound v.loc
  have cap := Nat.pow_le_pow_right (n := 2) (by decide) (show J.k+1 ≤ 11 by have := v.loc.1; omega)
  rw [nodes] at n
  rw [v.eq,SFit.sortBelow,price,price]
  omega

theorem finish_run (hs : Sel im) (hc : Installed im 0x3500) (link : Linked im) (v : J.Valid)
    {y : Job.Answer} (exit : J.Exit s y) (fit : FitsAnswer (htShape J.d.layer) y) :
    ∃ t k, k ≤ SFit.sortBelow false (htShape J.d.layer) + 100000 ∧ Steps im s k k t ∧
      MemEqOutside (ranges J.d) s t ∧ ResultAt J t y := by
  obtain ⟨sp,⟨pc,fail,rfl⟩|hit⟩ := exit
  · exact ⟨s,0,Nat.zero_le _,Steps.refl _,MemEqOutside.refl _ _,sp,pc,fail⟩
  obtain ⟨pc,hd,l,r,p,ans,tl,tr,el,er,il,ir,x,y',xl,yr,⟨ds,dec,_,digits⟩,eq⟩ := hit
  have low : (s.getReg .x2).toNat < 0xfa0000 := by
    rw [sp]; simp only [W,BitVec.toNat_ofNat]; have := v.below; omega
  obtain ⟨u,pre,pu,au,ix,iy,su,mu⟩ := init hs hc pc xl yr low
  have bounds := J.d.bounds
  have clear : MemEqOutside (ranges J.d) s u :=
    extend_range mu fun _ hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨(0x60040,cell (2*J.d.width)),by simp [ranges],le_rfl,by dsimp [cell]; omega⟩
  obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := v.rows hd
  have rooms := children v
  have L := check hs hc v.plan hd rl tl el il rooms.1 (by decide) x
  have R := check hs hc v.plan hd rr tr er ir rooms.2 (by decide) y'
  have rows : Eqr s u 0x40000 0x60000 := Eqr.of_out mu (by decide) (by simp)
  have slab (k : Nat) (kl : 2 ≤ k) (kh : k < 2*J.d.width) : Slab J.d s u k := by
    have := (v.plan.1 k kl kh).2.1
    have := WalkPlan.entry_room v.plan kl kh
    have := (WalkPlan.bucket_room v.plan (i := 1) le_rfl (by omega)).2
    exact Eqr.of_out mu (by unfold MEMORY_BYTES; omega) (by simp; omega)
  obtain ⟨w,n,bill,run,fr,_,out⟩ := pair hs (i := 1) le_rfl (by omega) L R pu au ix iy rows
    (fun k a b _ _ => slab k a b)
  have budget := allowance v
  have frame := clear.trans fr.mem
  have sw := fr.sp.trans (su.trans sp)
  split at out <;> rename_i cond
  · rw [if_pos cond] at eq
    subst y
    obtain ⟨t,rt,pt,fail,g,m⟩ := exhausted link out
    exact ⟨t,_,by omega,(pre.trans run).trans rt,fun q h => (m q).trans (frame q h),
      (g _ (by decide)).trans sw,pt,fail⟩
  · rw [if_neg cond] at eq
    obtain ⟨t,rt,pt,ok,st,mt⟩ := success hs hc out.1 out.2.1
    have final : MemEqOutside (ranges J.d) s t := fun q h => (mt q).trans (frame q h)
    have fitted := fit _ _ eq
    subst y
    refine ⟨t,_,by omega,(pre.trans run).trans rt,final,st.trans sw,pt,ok,
      ⟨fitted,Placed.output (out.2.2.1.move fun _ _ _ _ _ _ => mt _),
        Placed.output (out.2.2.2.move fun _ _ _ _ _ _ => mt _)⟩,?_⟩
    rw [dec,Option.getD_some]
    intro i hi
    have le := (by decide : ∀ l < 4, htL l ≤ 22) _ v.up.y.2
    refine (final _ ?_).trans (digits i hi)
    change ∀ r ∈ ranges J.d, (0x1260#64 + W (8*i)).toNat < r.1 ∨ r.2 ≤ (0x1260#64 + W (8*i)).toNat
    simp [ranges,W,BitVec.toNat_add]
    omega

def budget (J : Job) := J.work + (SFit.sortBelow false (htShape J.d.layer) + 100000)
def writes (J : Job) := J.writes ++ ranges J.d

theorem full_run (hs : Sel im) (hc : Installed im 0x3500) (link : Linked im) (sh : Shared im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (a : J.State s J.n SKIP_K) (pc : s.pc = sharedPC) (ra1 : s.getReg .x1 = 0x3388) (here : Here s 1)
    (initial : Packed.TreeAt J.d s (htShape J.d.layer) 1 (PSt.init (htShape J.d.layer))) :
    Amt im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) (budget J) fun t y _ calls =>
      MemEqOutside (writes J) s t ∧ ResultAt J t y ∧
      calls ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer := by
  have fit := fit_full J.ctx J.judge (fun _ _ _ => rfl) (htShape J.d.layer) J.k
  have run := Wk.Amt.inv (Job.full_run link sh v lower a pc ra1 here initial) fit
  rw [← bind_pure (fullUP ..)]
  refine Amt.bind run (Nat.le_add_right _ _) ?_
  rintro t y cost m bound ⟨⟨mem,exit,cap⟩,f⟩
  obtain ⟨u,n,bill,go,out,res⟩ := finish_run hs hc link v exit f
  refine (Amt.steps (k1 := n) (K := 0) go le_rfl le_rfl (Amt.pure ?_)).mono
    (by unfold budget; omega) (fun _ _ _ _ _ h => h)
  exact ⟨fun p hp => (out p fun r hr => hp r (List.mem_append_right _ hr)).trans
    (mem p fun r hr => hp r (List.mem_append_left _ hr)),res,cap⟩

theorem search_run (hs : Sel im) (hc : Installed im 0x3500) (link : Linked im) (sh : Shared im) (v : J.Valid) (lower : J.d.layer.val < 3)
    (a : J.State s J.n SKIP_K) (pc : s.pc = sharedPC) (ra1 : s.getReg .x1 = 0x3388) (here : Here s 1)
    (zero : ∀ i, 1 ≤ i → i < 2*J.d.width →
      s.getMem (W (stateAddr i+24)) = 0 ∧ s.getMem (W (stateAddr i+32)) = 0)
    (clear : ∀ i < (J.d.clearEnd-J.d.bucket 1)/8, s.getMem (W (J.d.bucket 1+8*i)) = 0) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) (budget J) fun t y c =>
      MemEqOutside (writes J) s t ∧ ResultAt J t y ∧
      c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
      c.cycles + 1900000 ≤ SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  have run := full_run hs hc link sh v lower a pc ra1 here (WalkPlan.init_tree v.plan zero clear a.desc.1)
  refine SimRun.conseq run le_rfl ?_
  rintro t y c ⟨cost,le,_,cyc,mem,exit,blocks⟩ _
  refine ⟨mem,exit,blocks,?_⟩
  rw [v.entries,← (v.caps lower).1] at blocks
  have := v.room lower
  unfold budget at le
  unfold ORACLE_QUERY_RISCV_CYCLES at cyc
  omega

def setupCode : List (BitVec 32) := [
  0x00040937#32,0x00001b37#32,0x08700b93#32,0x00100413#32,0x04090493#32,
  0x00cb3423#32,0x9fdff06f#32]

def c18Words : List (BitVec 32) := Sr.TopE.kgStub ++ (Sr.C18.sgTr ++ (Sr.C18.sgTr2 ++ [0x9fdff06f#32]))

theorem c18Words_length : c18Words.length = 10 := rfl

def start (win : BitVec 32) (rest : List (BitVec 32)) :=
  win :: (c18Words ++ rest)

structure SearchAt (im : Image) (sp : Word) (cl : Prop := Clipped.Installed im) : Prop extends Installed im sp where
  retry : Linked im cl
  stub : CodeAt im 0x26d4 Sr.TopE.kgStub
  tr : CodeAt im 0x26e0 Sr.C18.sgTr
  tr2 : CodeAt im 0x26ec Sr.C18.sgTr2

section
variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

def image := signer resume batch main fail (start win rest) extra

theorem image_size (space : resume.length+batch.length = 53) :
    (image resume batch main fail win rest extra).byteSize =
      132300 + 4*rest.length + extra.length := by
  rw [image,size _ _ _ _ _ _ space,show (start win rest).length = 11+rest.length by
    simp [start,c18Words_length]; omega]; omega

theorem image_valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 132300 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (image resume batch main fail win rest extra).Valid ⟨2753⟩ layout69 := by
  apply valid _ _ _ _ _ _ space he ha
  have len : (start win rest).length = 11+rest.length := by
    simp [start,c18Words_length]; omega
  omega

theorem image_link (space : resume.length+batch.length = 53) (hb : 950+rest.length < 2^32) :
    let im := image resume batch main fail win rest extra
    (∀ {cl : Prop}, cl → SearchAt im (fallbackSort offerPre) cl) ∧ Left.Marked im ∧ Guard.PreBlocks im ∧ CodeAt im 0x2414 Guard.pickCode ∧
    CodeAt im startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧
    CodeAt im 0x26fc rest := by
  have len : (start win rest).length = 11+rest.length := by
    simp [start,c18Words_length]; omega
  obtain ⟨inst,h,retry,guard,pick,enter,stop,c⟩ :=
    linked resume batch main fail (start win rest) extra space (by omega)
  refine ⟨fun hcl => ⟨inst,retry hcl,CodeAt.sub c 1 3 (by omega),CodeAt.sub c 4 3 (by omega),CodeAt.sub c 7 3 (by omega)⟩,
    h,guard,pick,enter,stop,CodeAt.sub c 0 1 (by omega),?_⟩
  have a := CodeAt.sub c 11 rest.length (by omega)
  rw [show (start win rest).drop 11 = rest from rfl,List.take_length] at a
  exact a
end

variable {im : Image} {s t : MachineState} {J : Job} {d : WalkPlan}

def count (d : WalkPlan) := (d.clearEnd-d.bucket 1)/8
def initCost (d : WalkPlan) := 3*count d+9

theorem clear_bounds (v : d.Valid) :
    0x700000 ≤ d.bucket 1 ∧ d.bucket 1%8 = 0 ∧ 0 < count d ∧
    d.bucket 1 + 8*count d = d.clearEnd ∧ d.clearEnd ≤ d.limit := by
  have b := d.bounds
  have le := WalkPlan.clear_le v
  have first := v.2 1 le_rfl (by omega)
  have last := (v.2 (d.width-1) (by omega) (by omega)).1
  have ha : d.clearEnd%8 = 0 := by unfold WalkPlan.clearEnd; omega
  have lo := (v.1 2 le_rfl (by omega)).2.1
  have mid := WalkPlan.entry_room v (i := 2) le_rfl (by omega)
  have z := (WalkPlan.bucket_end v (i := 1) le_rfl (by omega)).2
  unfold count
  omega

theorem init_cost (v : d.Valid) (lower : d.layer.val < 3) : initCost d ≤ 1769481 := by
  have := clear_bounds v
  have : d.limit = 0xb80000 := if_neg (by omega)
  unfold initCost
  omega

structure Input (J : Job) (s : MachineState) : Prop where
  rows : LinearRows J.d s
  ends : StagedEnds J.d s J.ends
  fix : OfferFix J.U s
  sp : s.getReg .x2 = W J.F
  offers : ub s 112 = W J.n
  skips : ub s 120 = W SKIP_K
  tree : s.getReg .x12 = W J.d.tree
  first : s.getReg .x6 = W (J.d.bucket 1)
  last : s.getReg .x7 = W J.d.clearEnd
  zero : ∀ i, 1 ≤ i → i < 2*J.d.width →
    s.getMem (W (stateAddr i+24)) = 0 ∧ s.getMem (W (stateAddr i+32)) = 0

theorem prepare_run (hop : CodeAt im 0x3384 Sr.C18.sgHopUp) (clr : CodeAt im 0x31b0 clearCode)
    (top : CodeAt im 0x31bc Setup.topCode) (v : J.Valid) (pc : s.pc = 0x3384) (a : Input J s) :
    ∃ t, Steps im s (initCost J.d) (initCost J.d) t ∧ t.pc = sharedPC ∧ t.getReg .x1 = 0x3388 ∧
      Here t 1 ∧ J.State t J.n SKIP_K ∧
      Packed.TreeAt J.d t (htShape J.d.layer) 1 (PSt.init (htShape J.d.layer)) ∧
      MemEqOutside (writes J) s t := by
  have b := J.d.bounds
  obtain ⟨lo,al,nz,len,le⟩ := clear_bounds v.plan
  obtain ⟨u0,r0,p0,x10,g0,m0⟩ := Sr.C18.hop_sg hop pc
  obtain ⟨u,ru,pu,_,gu,zero,mu⟩ := clear_run clr _ nz _ _ al
    (by unfold MEMORY_BYTES; omega) len u0 p0 ((g0 _ (by decide)).trans a.first)
    ((g0 _ (by decide)).trans a.last)
  have pktX1 : ∃ t, Steps im u 8 8 t ∧ t.pc = 0x31bc+32 ∧ t.getReg .x2 = u.getReg .x2 ∧
      t.getReg .x1 = u.getReg .x1 ∧ t.getReg .x8 = 1 ∧ t.getReg .x9 = W (stateAddr 1) ∧
      t.getReg .x18 = 0x40000 ∧ t.getReg .x22 = 0x1000 ∧ t.getReg .x23 = 135 ∧
      t.getMem 0x1008 = u.getReg .x12 ∧ t.getMem 0x1030 = 0 ∧ t.getMem 0x1038 = 0 ∧
      MemEqOutside [(0x1000,0x1060)] u t := by
    refine ⟨_,symRun_reloc Setup.topBlock (by decide) top u pu (by
      simp only [Result.obligs,Setup.topBlock.res,Oblig.all]),bv_reloc_pc0 0x31bc 32,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro q hq
    have b : q.toNat < 0x1000 ∨ 0x1060 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    rw [SymState.toState_getMem,memEval_eq_of_ne]
    intro kv he
    simp only [Setup.topBlock.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> intro eq <;> subst q <;> simp only [Addr.eval] at b <;> revert b <;> decide
  obtain ⟨t,rt,pt,sp,ra,root,row,base,hash,rad,tw,_,_,mt⟩ := pktX1
  have run := (r0.trans ru).trans rt
  rw [show 1+3*count J.d+8 = initCost J.d by unfold initCost; omega] at run
  have out : MemEqOutside [(0x1000,0x1060),(0x700000,J.d.limit)] s t := by
    intro p hp
    have low : p.toNat < 0x1000 ∨ 0x1060 ≤ p.toNat := hp (0x1000,0x1060) (by simp)
    have high : p.toNat < 0x700000 ∨ J.d.limit ≤ p.toNat := hp (0x700000,J.d.limit) (by simp)
    rw [mt p (by simp; omega),mu p (by simp; omega),m0]
  have keep (p : Nat) (l : 0x1060 ≤ p) (h : p < 0x700000) : t.getMem (W p) = s.getMem (W p) := by
    apply out
    rw [W,bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
  have read (i : Nat) (hi : i < 2*J.d.width) (off : Nat) (h : off < 64) :
      t.getMem (W (stateAddr i+off)) = s.getMem (W (stateAddr i+off)) :=
    keep _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  have rows : RowFrame J.d s t := ⟨fun i hi off h _ => read i hi off h,
    fun p l h => keep p (by omega) (by omega)⟩
  have same (i : Nat) (hi : i ≤ 120) : ub t i = ub s i :=
    keep _ (by unfold UB; omega) (by unfold UB; omega)
  have f := a.fix
  have desc := rows.descriptors (a.rows.descriptors a.ends)
  have here : Here t 1 := ⟨root,row,base⟩
  obtain ⟨ro,tab,clip⟩ := Job.readonly_frame f out (by simp [WDp.Dual.metaBase]; omega)
  refine ⟨t,run,pt.trans (by decide),ra.trans ((gu _ (by decide)).trans x10),here,
    ⟨desc,⟨(same _ (by decide)).trans f.hd,
    (same _ (by decide)).trans f.tree,(same _ (by decide)).trans f.z6,
    (same _ (by decide)).trans f.z7,(same _ (by decide)).trans f.cr,
    (same _ (by decide)).trans f.m,f.addr,ro,tab,clip⟩,sp.trans ((gu _ (by decide)).trans ((g0 _ (by decide)).trans a.sp)),
    (same _ (by decide)).trans a.offers,(same _ (by decide)).trans a.skips,
    tw.trans ((gu _ (by decide)).trans ((g0 _ (by decide)).trans a.tree)),base,hash,rad⟩,?_,?_⟩
  · refine WalkPlan.init_tree v.plan ?_ ?_ desc.1
    · intro i il ih
      rw [read i ih 24 (by decide),read i ih 32 (by decide)]
      exact a.zero i il ih
    · intro i hi
      have h : J.d.bucket 1+8*i < 2^64 := by change i < count J.d at hi; omega
      rw [mt _ (by simp [bv_ofNat_toNat_of_lt h]; change i < count J.d at hi; omega),zero i hi]
  · exact fun p hp => out p fun r hr => hp r (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [writes,Job.writes])

theorem clear_search (hs : Sel im) (hc : SearchAt im 0x3500) (sh : Shared im)
    (hop : CodeAt im 0x3384 Sr.C18.sgHopUp) (clr : CodeAt im 0x31b0 clearCode)
    (top : CodeAt im 0x31bc Setup.topCode) (v : J.Valid) (lower : J.d.layer.val < 3)
    (pc : s.pc = 0x3384) (a : Input J s) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k) (initCost J.d + budget J)
      fun t y c => MemEqOutside (writes J) s t ∧ ResultAt J t y ∧
        c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
        c.cycles + 130519 ≤ SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  obtain ⟨u,go,pu,ra,here,state,initial,mu⟩ := prepare_run hop clr top v pc a
  have run := full_run hs hc.toInstalled hc.retry sh v lower state pu ra here initial
  refine SimRun.conseq (SimRun.steps_then go run) le_rfl ?_
  rintro t y c ⟨c',⟨cost,le,_,cyc,mem,exit,blocks⟩,_,rfl⟩ _
  refine ⟨mu.trans mem,exit,by simpa only [ExecCost.add,Nat.zero_add] using blocks,?_⟩
  rw [v.entries,← (v.caps lower).1] at blocks
  have := v.room lower
  have := init_cost v.plan lower
  unfold budget at le
  unfold ORACLE_QUERY_RISCV_CYCLES at cyc
  simp only [ExecCost.add]
  omega

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Twins


namespace ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact
open ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def gridSlice : List (BitVec 32) := [0x058000ef#32, 0x026505b3#32, 0x02653633#32, 0x40700333#32, 0x007596b3#32, 0x0065d733#32, 0x007617b3#32, 0x00f76733#32,
  0x006657b3#32, 0x01128333#32, 0x10033503#32, 0x7480006f#32, 0x0062d23b#32, 0x7200006f#32]
def signWb := wbWords.take 31 ++ gridSlice ++ (wbWords.drop 45).take 8 ++
  ((_root_.ShrincsGolfCandidate.S2769.Machine.Sr.Packed.Setup.code.drop 8).take 13 ++ [0x04018193#32, 0x03408067#32]) ++
  [0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x93030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x59070613#32, 0x00fd66b7#32, 0xaf8ff06f#32] ++ wbWords.drop 78
def signBank := bank.take 56 ++ signWb ++ bank.drop 141
theorem signBank_len : signBank.length = 201 := rfl

theorem signSites {im : Image} (h : CodeAt im 0x26fc signBank) : Sites im := by
  refine ⟨CodeAt.sub h 0 23 (by decide), CodeAt.sub h 23 3 (by decide), ?_, ?_⟩
  · intro l
    unfold target traceLoop
    cases isTop l
    · exact CodeAt.sub h 26 7 (by decide)
    · exact CodeAt.sub h 33 14 (by decide)
  · intro l tr mode
    have o0 := CodeAt.sub h 141 2 (by decide)
    have o1 := CodeAt.sub h 144 2 (by decide)
    have s0 := CodeAt.sub h 147 2 (by decide)
    have s1 := CodeAt.sub h 150 2 (by decide)
    have s3 := CodeAt.sub h 198 2 (by decide)
    cases tr
    · fin_cases l
      · exact o0
      · exact o1
      · exact o0
      · exact False.elim ((by decide : ¬ GoodMode 3 false) mode)
    · fin_cases l; exacts [s0,s1,s0,s3]

end ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Trace.Compact

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv Survive Sr.UO Sr.UO.Retry

namespace Survive.Link
set_option maxRecDepth 8000

def cashWords : List (BitVec 32) := [
  0x00000c13#32, 0x003c1293#32, 0x005b0333#32, 0x0e833303#32, 0x005b82b3#32, 0x000a0c93#32, 0x0482ba03#32, 0x000c0293#32,
  0x67d0176f#32, 0x000c8a13#32, 0x00050493#32, 0x00030913#32, 0x000e0693#32, 0x07400aef#32, 0x001c0c13#32, 0x00400293#32,
  0xfc5c62e3#32, 0xd68ff06f#32, 0x00053703#32, 0x00853783#32, 0x01053803#32, 0x01853883#32, 0x09f70293#32, 0x09f2b313#32,
  0x00678eb3#32, 0x010282b3#32, 0x0102b333#32, 0x011e83b3#32, 0x00638eb3#32, 0x0113ea63#32, 0x007ee863#32, 0x09f2b313#32,
  0xf6128293#32, 0x406e8eb3#32, 0x00553023#32, 0x01d53423#32, 0x01050513#32, 0xfab51ae3#32, 0x7d50106f#32, 0x001f1293#32,
  0x01e282b3#32, 0x53c0106f#32, 0x00591293#32, 0x005482b3#32, 0x0182b303#32, 0x006a3023#32, 0x8fcff06f#32, 0x0104b383#32,
  0x000c02b7#32, 0x00639e13#32, 0x01c282b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32,
  0x0302b883#32, 0x00130c13#32, 0x00000d13#32, 0x00030e13#32, 0x00300a13#32, 0x00030c93#32, 0x0143d0b3#32, 0x01409533#32,
  0x40a383b3#32, 0x01039393#32, 0x03009093#32, 0x0e0b3583#32, 0x001585b3#32, 0x01ca1993#32, 0x007989b3#32, 0x50098513#32,
  0x021e1e13#32, 0x01c50533#32, 0x100000b7#32, 0x401989b3#32, 0x30098993#32, 0x003a1093#32, 0x016080b3#32, 0x2380ba83#32,
  0x001a0a13#32, 0x001a1a13#32, 0x000020b7#32, 0x4b008093#32, 0xfb008067#32, 0x40530a33#32, 0x008000ef#32, 0xf99ff06f#32,
  0x00a402b7#32, 0x00b41313#32, 0x006282b3#32, 0x005c1313#32, 0x00530333#32, 0x005c9393#32, 0x005383b3#32, 0x0006b603#32,
  0x0086b683#32, 0x00073783#32, 0x00873803#32, 0xff833703#32, 0x3f83b883#32, 0x000c8d13#32, 0x00000e13#32, 0x0104b383#32,
  0x0184e303#32, 0x00008067#32, 0x03039393#32, 0x0e0b3583#32, 0x007585b3#32, 0x00189893#32, 0x01170733#32, 0x02871713#32,
  0x50070513#32, 0x00ab3023#32, 0x00bb3423#32, 0x00cb3823#32, 0x00db3c23#32, 0x02fb3023#32, 0x030b3423#32, 0x020b3823#32,
  0x020b3c23#32, 0x000030b7#32, 0x38808093#32, 0x5e40006f#32, 0x000402b7#32, 0xf00f8813#32, 0xf60f8e93#32, 0x0602b503#32,
  0x08700313#32, 0x03900393#32, 0xf8000893#32, 0xb05ff0ef#32, 0xf20f8813#32, 0xf60f8e93#32, 0x5880006f#32, 0x000042b7#32,
  0x5302b303#32, 0xfff30313#32, 0x5262b823#32, 0x6880006f#32, 0x0204e303#32, 0x08031e63#32, 0x01c4e303#32, 0x00141413#32,
  0x00640433#32, 0x00641493#32, 0x012484b3#32, 0x0184e303#32, 0x0004e383#32, 0x20737e63#32, 0x0284b383#32, 0xfc039ae3#32,
  0xe5dff06f#32, 0x0006b603#32, 0x0086b683#32, 0x00073783#32, 0x00873803#32, 0x0104b383#32, 0x01039393#32, 0x60038393#32,
  0xffc28293#32, 0x01c29293#32, 0x00538533#32, 0x0e0b3583#32, 0xf35ff06f#32, 0x000022b7#32, 0x80028293#32, 0x00002337#32,
  0x93030313#32, 0x00058393#32, 0x0002be03#32, 0x02ae0e33#32, 0x007e0e33#32, 0x020e1e93#32, 0x020ede93#32, 0x01d2b023#32,
  0x020e5393#32, 0x00828293#32, 0xfe62e0e3#32, 0x000f8067#32, 0x46800fef#32, 0x05c0006f#32, 0x0183ec03#32, 0x00030c93#32,
  0x4700006f#32, 0x46c00fef#32, 0x4a80006f#32, 0xffc30313#32, 0x790d0d13#32, 0x00031a63#32, 0x10000a93#32, 0x06000d93#32,
  0x00ffed37#32, 0x7b0d0d13#32, 0xff0d0c93#32, 0x5810106f#32, 0xff2b0293#32, 0x00029663#32, 0x380d0d13#32, 0x3800106f#32,
  0x00fead37#32, 0xcc0d0d13#32, 0x5650106f#32, 0x00000013#32, 0x014eee83#32, 0x03d4a023#32, 0x00100313#32, 0x12640c63#32,
  0x0284b283#32, 0x00300313#32, 0xe062e6e3#32, 0xf0629ce3#32, 0xe11ff0ef#32, 0xe55ff06f#32, 0x0a080863#32, 0x00050e13#32,
  0x00058e93#32, 0x00060f13#32, 0x00001537#32, 0x00e53423#32, 0x02053023#32, 0x02053423#32, 0x02053823#32, 0x02053c23#32,
  0x00000293#32, 0x04000593#32, 0x00001637#32, 0x04060613#32, 0x08700713#32, 0x00079663#32, 0x00088463#32, 0x08f00713#32,
  0x02179313#32, 0x0066e6b3#32, 0x00100893#32, 0x02189893#32, 0x028f1393#32, 0x0076e333#32, 0x00653023#32, 0x01c53823#32,
  0x01d53c23#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32, 0x01063f83#32, 0x02efffb3#32, 0x08700713#32, 0x007e9e93#32,
  0x007ede93#32, 0x039f9393#32, 0x007eeeb3#32, 0x007fdf13#32, 0x011686b3#32, 0xfff80813#32, 0xfa081ce3#32, 0x000e0513#32,
  0x000e8593#32, 0x000f0613#32, 0x00008067#32, 0x00001537#32, 0x0e853283#32, 0x00c29293#32, 0x00428293#32, 0x00553023#32,
  0x0e053283#32, 0x0092d293#32, 0x00553423#32, 0x02053823#32, 0x02053c23#32, 0x1140206f#32, 0x000012b7#32, 0x00550463#32,
  0x1890106f#32, 0xcb9fe06f#32, 0x5002bc03#32, 0x00000a13#32, 0x20000a93#32, 0x00600b93#32, 0x00000d93#32, 0x4110006f#32,
  0x002b3293#32, 0x005a91b3#32, 0x000b0fb7#32, 0xb70fe06f#32, 0x0440006f#32, 0x0040006f#32, 0xf19fe1ef#32, 0xb78ff06f#32,
  0x10833583#32, 0x06500f6f#32, 0x011f8333#32, 0x00033503#32, 0x00833583#32, 0x01033603#32, 0x04d00f6f#32, 0x000eb503#32,
  0x008eb583#32, 0x010eb603#32, 0x03d00f6f#32, 0x55d0106f#32, 0x0d10006f#32, 0x00fa0137#32, 0x6880106f#32
]

theorem cashWords_length : cashWords.length = 303 := rfl

def holeCode : List (BitVec 32) := cashWords

def lowerFolds (rest : List (BitVec 32)) :=
  Fold91.Trace.Compact.signBank ++ (Fold91.Trace.Compact.leafCode 0 ++ ([0x00008067#32] ++
    (holeCode ++ rest)))

theorem lower_length (rest : List (BitVec 32)) :
    (lowerFolds rest).length = 579 + rest.length := by
  simp only [lowerFolds,holeCode,cashWords_length,List.length_append,Fold91.Trace.Compact.signBank_len,
    Fold91.Trace.leaf_length,List.length_cons,List.length_nil,List.length_replicate]
  omega

def lowerImage (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte) :=
  Twins.image resume batch main fail win (lowerFolds rest) extra

def foldEntry (l : Fin 4) : Word := Fold91.Trace.Compact.ordinary l

structure LowerAt (im : Image) : Prop where
  fold : ∀ l : Fin 4, CodeAt im (Fold91.Trace.Compact.core l) (Fold91.Trace.Compact.leafCode l)
  ret : ∀ l : Fin 4, CodeAt im (Fold91.next (Fold91.Trace.Compact.core l)
    (Fold91.Trace.Compact.leafCode l)) [0x00008067#32]
  bank : CodeAt im 0x26fc Fold91.Trace.Compact.signBank
  hole : CodeAt im 0x2b4c holeCode

variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

theorem lower_size (space : resume.length+batch.length = 53) :
    (lowerImage resume batch main fail win rest extra).byteSize =
      134616 + 4*rest.length + extra.length := by
  rw [lowerImage,Twins.image_size _ _ _ _ _ _ _ space,lower_length]; omega

theorem lower_valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 134616 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (lowerImage resume batch main fail win rest extra).Valid ⟨2753⟩ layout69 := by
  apply Twins.image_valid _ _ _ _ _ _ _ space he ha
  rw [lower_length]; omega

theorem lower_link (space : resume.length+batch.length = 53) (hb : 1529+rest.length < 2^32) :
    let im := lowerImage resume batch main fail win rest extra
    LowerAt im ∧ (∀ {cl : Prop}, cl → Twins.SearchAt im (fallbackSort offerPre) cl) ∧ Left.Marked im ∧ Guard.PreBlocks im ∧
    CodeAt im 0x2414 Guard.pickCode ∧ CodeAt im Sr.UO.startPC [main] ∧
    CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧ CodeAt im 0x3008 rest := by
  obtain ⟨search,mark,guard,pick,enter,stop,ok,code⟩ :=
    Twins.image_link resume batch main fail win (lowerFolds rest) extra space
      (by rw [lower_length]; omega)
  unfold lowerFolds at code
  obtain ⟨bank,q⟩ := Fold91.split_code code
  obtain ⟨loop,q⟩ := Fold91.split_code q
  obtain ⟨ret0,q⟩ := Fold91.split_code q
  obtain ⟨hole,tail⟩ := Fold91.split_code q
  exact ⟨⟨fun _ => loop,fun _ => ret0,bank,hole⟩,search,mark,guard,pick,enter,stop,ok,tail⟩

end Survive.Link

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Fold91
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

theorem LowerAt.leaf_return {im : Image} {l : Fin 4} {tree lf src dst : Nat}
    {s : MachineState} {co : List Nat} (hc : LowerAt im) (hl : l.val < 3)
    (space : Space src dst) (hlo : lf < htN l) (pc : s.pc = foldEntry l)
    (mode : s.getReg .x8 = foldEntry l)
    (h : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s) :
    SimRun im s (PairedVerify.NewRow.htLeafM l tree lf co false) ((Trace.Compact.plainPrice l (row91 l).size).steps + 2)
      fun t y k => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ y.1.length = 3 ∧ y.2 = [] ∧
        (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
        Buffers l tree 0 (fun _ _ => 0) t ∧ RegsPreserved Trace.Compact.clob s t ∧
        MemEqOutside (genRange dst) s t ∧ k = (Trace.Compact.plainPrice l (row91 l).size).add ⟨2,2,0,0⟩ := by
  have bound : htN l ≤ 1024 := (Sr.TopE.ht_rows _ l.isLt).2.1
  have bank := Trace.Compact.signSites hc.bank
  have pre := Trace.Compact.enter_mode (l := l) (tr := false) (Or.inr hl) bank pc
  let v := s.setPC (Trace.Compact.core l)
  have gv : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) v :=
    Trace.Compact.leave_gen _ h
  have run := Trace.Compact.ordinary_leaf (tabBounds l) space (hlo.trans_le bound) bank rfl hl
    (show v.getReg .x8 = Trace.Compact.ordinary l from mode) (hc.fold l) rfl gv
  rw [show (Trace.Compact.plainPrice l (row91 l).size).steps + 2 =
    1 + (Trace.Compact.plainPrice l (row91 l).size).steps + 1 by omega]
  refine (SimRun.steps_then pre run).then_steps_var ?_
  rintro u y k ⟨_,⟨p,len,out,roots,bufs,regs,mem,rfl⟩,_,rfl⟩ _
  refine ⟨1,1,_,le_rfl,Steps.of_ret (hc.ret l) 0 rfl u (by simpa using p),?_,len,out,roots,?_,?_,?_,?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [regs .x1 (by decide)]; rfl
  · exact bufs.keep (tabBounds l) ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  · exact fun r hr => regs r hr
  · exact fun a ha => mem a ha
  · simp only [ExecCost.add,ExecCost.mk.injEq]; omega

end ShrincsGolfCandidate.S2769.Machine.Survive.Link

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv Survive Sr.UO Sr.UO.Retry

namespace Survive.Link
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def savedFolds (rest : List (BitVec 32)) :=
  Fold91.Trace.flushCode ++ ([0x00008067#32] ++ rest)

theorem saved_length (rest : List (BitVec 32)) :
    (savedFolds rest).length = 2 + rest.length := by
  simp only [savedFolds,Fold91.Trace.flushCode,List.length_append,List.length_cons,List.length_nil]
  omega

def savedImage (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte) :=
  lowerImage resume batch main fail win (savedFolds rest) extra

def savedEntry (l : Fin 4) : Word := Fold91.Trace.Compact.saved l

structure SavedAt (im : Image) : Prop extends LowerAt im where
  flush : CodeAt im 0x3008 Fold91.Trace.flushCode
  done : CodeAt im 0x300c [0x00008067#32]

variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

theorem saved_size (space : resume.length+batch.length = 53) :
    (savedImage resume batch main fail win rest extra).byteSize =
      134624 + 4*rest.length + extra.length := by
  rw [savedImage,lower_size _ _ _ _ _ _ _ space,saved_length]; omega

theorem saved_valid (space : resume.length+batch.length = 53)
    (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 134624 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (savedImage resume batch main fail win rest extra).Valid ⟨2753⟩ layout69 := by
  apply lower_valid _ _ _ _ _ _ _ space he ha
  rw [saved_length]; omega

theorem saved_link (space : resume.length+batch.length = 53) (hb : 1531+rest.length < 2^32) :
    let im := savedImage resume batch main fail win rest extra
    SavedAt im ∧ (∀ {cl : Prop}, cl → Twins.SearchAt im (fallbackSort offerPre) cl) ∧ Left.Marked im ∧ Guard.PreBlocks im ∧
    CodeAt im 0x2414 Guard.pickCode ∧ CodeAt im Sr.UO.startPC [main] ∧
    CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧ CodeAt im 0x3010 rest := by
  obtain ⟨lower,search,mark,guard,pick,enter,stop,ok,code⟩ :=
    lower_link resume batch main fail win (savedFolds rest) extra space
      (by rw [saved_length]; omega)
  unfold savedFolds at code
  obtain ⟨flush,q⟩ := Fold91.split_code code
  obtain ⟨done,tail⟩ := Fold91.split_code q
  exact ⟨⟨lower,flush,done⟩,search,mark,guard,pick,enter,stop,ok,tail⟩

end Survive.Link

variable {resume batch : List (BitVec 32)} {main fail win : BitVec 32}
    {rest : List (BitVec 32)} {extra : List Byte}

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link Packed

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev W := BitVec.ofNat 64

/-- Write the parent WOTS packet and budgets, then transfer to the bucket
clear. x12 still holds the child tree for all non-root queries.
Yukon R-s (idea: Yukon K5): words 0..1 dispatch on sp (the top search, sp = 0xfa0000, goes on to the
bucket clear at 0x31b0), and the last two stores sit in `callRest` at 0x3134, reached by word 11 (x27 is dead on
the top path). -/
def callCode : List (BitVec 32) := [0x00fa0db7#32, 0x2fb17863#32, 0x008000ef#32, 0x2e80006f#32, 0x00005db7#32, 0x900d8d93#32, 0x00d00f93#32, 0x00adb023#32,
  0x00bdb423#32, 0x020db823#32, 0x020dbc23#32, 0x0780006f#32]

def callRest : List (BitVec 32) := [0x07cdb023#32, 0x07ddb423#32, 0x7980006f#32]

def pathHeadWords : List (BitVec 32) := [
  0x000012b7#32,0x1182b303#32,0x00531313#32,0x000039b7#32,0x0a098993#32,0x006989b3#32,
  0x0602b823#32,0x0602bc23#32,0x0802b023#32,0x0802b423#32,0x0a028413#32,0x00002a37#32,
  0xa20a0a13#32,0x00028b13#32,0x0001abb7#32,0x9d1ff06f#32]

/-- Yukon R-s2 (idea: Yukon K5; layout survey: unit W): the signer's rank extraction words 9..20
(`ranksCode.drop 9`), at 0x3180. -/
def ranksTailWords : List (BitVec 32) := [
  0xeca58593#32, 0x00ff32b7#32, 0xeca5c303#32, 0x006282b3#32,
  0x0005c303#32, 0x96628823#32, 0x00158593#32, 0xfec596e3#32,
  0xe55fe06f#32, 0xfff28293#32, 0x003b1313#32, 0xedcff06f#32]

def topBody : List (BitVec 32) :=
  0xee1ff06f#32 :: (callRest ++ (pathHeadWords ++ (ranksTailWords ++
    (Packed.clearCode ++ Setup.topCode))))

shrincs_block callTest := symRun {} (callCode.take 2) 0x3090#64 2
shrincs_block callStart := symRun {} ((callCode.drop 2).take 1) 0x3098#64 1
shrincs_block callStop := symRun {} ((callCode.drop 3).take 1) 0x309c#64 1
shrincs_block callBlock := symRun { noAlias := true } (callCode.drop 4) 0x30a0#64 8
shrincs_block callRet := symRun { noAlias := true } Twins.initReturn 0x38d4#64 3
shrincs_block callTail := symRun { noAlias := true } callRest 0x3134#64 3

structure Parent (s : MachineState) (U : Up) : Prop where
  header : s.getReg .x10 = W (TAG_H_WOTS + U.y * 2^8 + U.lf * 2^12)
  tree : s.getReg .x11 = W U.tree
  carry : s.getReg .x28 = W U.cr
  metadata : s.getReg .x29 = W U.m
  addr : U.m = RO_META + 128*U.y
  ro : Survive.RodataAt s
  tables : Survive.DataAt WDp.Dual.tables WDp.Dual.metaBase s
  clip : Mid.Clip.Loaded s
theorem Parent.frame {s t : MachineState} {U : Up} {rs : List (Nat × Nat)}
    (p : Parent s U) (m : MemEqOutside rs s t) (b : ∀ r ∈ rs, r.2 ≤ WDp.Dual.metaBase) :
    Survive.RodataAt t ∧ Survive.DataAt WDp.Dual.tables WDp.Dual.metaBase t ∧ Mid.Clip.Loaded t := by
  have keep (a : Word) (ha : WDp.Dual.metaBase ≤ a.toNat) :
      t.getMem a = s.getMem a := m a (fun r hr => Or.inr ((b r hr).trans ha))
  refine ⟨ro_frame p.ro m (fun r hr => (b r hr).trans (by decide)),?_,
    (keep _ (by decide)).trans p.clip.1,(keep _ (by decide)).trans p.clip.2⟩
  intro i hi
  have h := hi
  rw [WDp.Dual.lengths.2.1] at h
  have small : WDp.Dual.metaBase < 2 ^ 24 := by decide
  rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
  exact p.tables i hi
variable {im : Image} {s t : MachineState} {J : Job}

structure SharedInit (im : Image) : Prop where
  first : CodeAt im 0x3090 callCode
  more : CodeAt im 0x3134 callRest
  last : CodeAt im 0x38d4 Twins.initReturn

theorem call_test (hc : CodeAt im 0x3090 callCode) (pc : s.pc = 0x3090) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if (s.getReg .x2).ult 0xfa0000#64 then 0x3098#64 else 0x3384#64) ∧
      RegsPreserved [.x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im 0x3090 (callCode.take 2) := by simpa using CodeAt.sub hc 0 2 (by decide)
  refine ⟨_,symRun_sound callTest c s pc trivial,?_,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  change (if (!(s.getReg .x2).ult 0xfa0000#64) = true then 13188#64 else 12440#64) = _
  generalize (s.getReg .x2).ult 0xfa0000#64 = b
  cases b <;> rfl




theorem shared_run (site : SharedInit im) (pc : s.pc = 0x30a0) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      RegsPreserved [.x27,.x31] s t ∧ MemEqOutside [(UB,UB+128)] s t ∧
      ub t 0 = s.getReg .x10 ∧ ub t 8 = s.getReg .x11 ∧ ub t 48 = 0 ∧ ub t 56 = 0 ∧
      ub t 96 = s.getReg .x28 ∧ ub t 104 = s.getReg .x29 ∧
      ub t 112 = s.getReg .x30 ∧ ub t 120 = W SKIP_K := by
  have hB : CodeAt im 0x30a0 (callCode.drop 4) := CodeAt.sub site.first 4 8 (by decide)
  have r2 := symRun_sound callBlock hB s pc (by simp only [Result.obligs,callBlock.res,Oblig.all])
  let a := callBlock.res.toState s
  have e27 : a.getReg .x27 = 0x4900#64 := rfl
  have r3 := symRun_sound callTail site.more a rfl (by
    simp only [Result.obligs,callTail.res,Oblig.all]
    refine ⟨?_,?_⟩ <;> simp only [Oblig.holds,Addr.eval,E.eval,e27] <;> decide)
  let b := callTail.res.toState a
  have b27 : b.getReg .x27 = 0x4900#64 := rfl
  have r4 := symRun_sound callRet site.last b rfl (by
    simp only [Result.obligs,callRet.res,Oblig.all]
    refine ⟨?_,?_⟩ <;> simp only [Oblig.holds,Addr.eval,E.eval,b27] <;> decide)
  let t := callRet.res.toState b
  have g2 : RegsPreserved [.x27,.x31] s a := SymState.regsPreserved rfl s _
  have g3 : RegsPreserved [] a b := SymState.regsPreserved rfl a _
  have g4 : RegsPreserved [] b t := SymState.regsPreserved rfl b _
  refine ⟨t,(r2.trans r3).trans r4,rfl,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact g2.trans (show RegsPreserved [] a t from g3.trans g4 (by decide) (by decide)) (by decide) (by decide)
  · intro p h
    have low : p.toNat < UB ∨ UB+128 ≤ p.toNat := h _ (List.mem_cons_self ..)
    have m1 : a.getMem p = s.getMem p := by
      rw [show a = callBlock.res.toState s by rfl,Result.toState,SymState.toState_getMem,memEval_eq_of_ne]
      intro kv he
      simp only [callBlock.res,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl <;> intro eq <;> subst p <;>
        simp only [Addr.eval] at low <;> revert low <;> decide
    have m2 : b.getMem p = a.getMem p := by
      rw [show b = callTail.res.toState a by rfl,Result.toState,SymState.toState_getMem,memEval_eq_of_ne]
      intro kv he
      simp only [callTail.res,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl <;> intro eq <;> subst p <;>
        simp only [Addr.eval,E.eval,e27] at low <;> revert low <;> decide
    rw [show t = callRet.res.toState b by rfl,Result.toState,SymState.toState_getMem,memEval_eq_of_ne,m2,m1]
    intro kv he
    simp only [callRet.res,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> intro eq <;> subst p <;>
      simp only [Addr.eval,E.eval,b27] at low <;> revert low <;> decide

theorem call_run (site : SharedInit im) (pc : s.pc = 0x3090)
    (lt : (s.getReg .x2).ult 0xfa0000#64 = true)
    {U : Up} {n : Nat} (a : Parent s U) (num : s.getReg .x30 = W n) :
    ∃ t, Steps im s 18 18 t ∧ t.pc = 0x3384 ∧ RegsPreserved [.x1,.x27,.x31] s t ∧
      MemEqOutside [(UB,UB+128)] s t ∧ OfferFix U t ∧
      ub t 112 = W n ∧ ub t 120 = W SKIP_K := by
  obtain ⟨s1,r1,p1,g1,m1⟩ := call_test site.first pc
  rw [if_pos lt] at p1
  have pre := symRun_sound callStart (CodeAt.sub site.first 2 1 (by decide)) s1 p1 trivial
  let v := callStart.res.toState s1
  obtain ⟨u,run,pu,gu,mu,hd,tr,z6,z7,cr,metaWord,ct,sk⟩ := shared_run site (s := v) rfl
  have pend : u.pc = 0x309c := by
    rw [pu]; simp only [v,Result.toState,SymState.toState_getReg,callStart.res,RegFile.get,E.eval,BinOp.eval,p1] <;> decide
  have post := symRun_sound callStop (CodeAt.sub site.first 3 1 (by decide)) u pend trivial
  let t := callStop.res.toState u
  have mem : MemEqOutside [(UB,UB+128)] s t := fun p h => (mu p h).trans (m1 p)
  obtain ⟨ro,tab,clip⟩ := a.frame mem (by simp [UB,WDp.Dual.metaBase])
  refine ⟨t,((r1.trans pre).trans run).trans post,rfl,?_,mem,
    ⟨hd.trans ((g1 _ (by decide)).trans a.header),tr.trans ((g1 _ (by decide)).trans a.tree),z6,z7,
     cr.trans ((g1 _ (by decide)).trans a.carry),metaWord.trans ((g1 _ (by decide)).trans a.metadata),a.addr,ro,tab,clip⟩,
     ct.trans ((g1 _ (by decide)).trans num),sk⟩
  have gv : RegsPreserved [.x1] s1 v := SymState.regsPreserved rfl s1 _
  have gm : RegsPreserved [.x1,.x27] s v := g1.trans gv (by decide) (by decide)
  have gt : RegsPreserved [] u t := SymState.regsPreserved rfl u _
  have gn : RegsPreserved [.x27,.x31] v t := gu.trans gt (by decide) (by decide)
  exact gm.trans gn (by decide) (by decide)

theorem call_top (hc : CodeAt im 0x3090 callCode) (pc : s.pc = 0x3090)
    (ge : 0xfa0000 ≤ (s.getReg .x2).toNat) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = 0x3384 ∧ RegsPreserved [.x27] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t,r,p,g,m⟩ := call_test hc pc
  rw [if_neg (by simp [BitVec.ult]; omega)] at p
  exact ⟨t,r,p,g,m⟩

theorem input (site : SharedInit im) (pc : s.pc = 0x3090)
    (lt : (s.getReg .x2).ult 0xfa0000#64 = true)
    (a : Parent s J.U) (num : s.getReg .x30 = W J.n)
    (rows : LinearRows J.d s) (ends : StagedEnds J.d s J.ends)
    (sp : s.getReg .x2 = W J.F) (tree : s.getReg .x12 = W J.d.tree)
    (first : s.getReg .x6 = W (J.d.bucket 1)) (last : s.getReg .x7 = W J.d.clearEnd)
    (zero : ∀ i, 1 ≤ i → i < 2*J.d.width →
      s.getMem (W (stateAddr i+24)) = 0 ∧ s.getMem (W (stateAddr i+32)) = 0) :
    ∃ t, Steps im s 18 18 t ∧ t.pc = 0x3384 ∧
      MemEqOutside [(UB,UB+128)] s t ∧ Twins.Input J t := by
  obtain ⟨t,run,pt,gt,mem,fix,offers,skips⟩ := call_run site pc lt a num
  have b := J.d.bounds
  have row (i : Nat) (ih : i < 2*J.d.width) (x : Nat) (hx : x < 64) :
      t.getMem (BitVec.ofNat 64 (stateAddr i+x)) = s.getMem (BitVec.ofNat 64 (stateAddr i+x)) := by
    apply mem
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp [UB,stateAddr]; omega
  have base (i : Nat) (ih : i < 2*J.d.width) :
      t.getMem (BitVec.ofNat 64 (stateAddr i)) = s.getMem (BitVec.ofNat 64 (stateAddr i)) := row i ih 0 (by decide)
  refine ⟨t,run,pt,mem,⟨⟨?_,?_,?_⟩,⟨ends.size,?_⟩,fix,(gt _ (by decide)).trans sp,offers,skips,
    (gt _ (by decide)).trans tree,(gt _ (by decide)).trans first,(gt _ (by decide)).trans last,?_⟩⟩
  · intro i il ih
    rw [base i ih,row i ih 8 (by decide)]; exact rows.slots i il ih
  · intro i il ih
    dsimp only
    rw [row i ih 16 (by decide),row i ih 40 (by decide)]; exact rows.tip i il ih
  · intro i il ih
    obtain ⟨c,m,r,z,h⟩ := rows.join i il ih
    have hi : i < 2*J.d.width := by omega
    rw [row i hi 40 (by decide),row i hi 16 (by decide)]
    refine ⟨c,m,⟨r.align,r.bound,?_,?_,?_⟩,z,h⟩
    · rw [base i hi]; exact r.modulus
    · rw [row i hi 8 (by decide)]; exact r.buckets
    · rw [row i hi 48 (by decide)]; exact r.radix
  · intro lf hl j hj
    have keep (d : Nat) (hd : d ≤ 16) :
        t.getMem (W (0xd4000+72*lf+24*j)+W d) = s.getMem (W (0xd4000+72*lf+24*j)+W d) := by
      apply mem
      rw [W,← BitVec.ofNat_add,bv_ofNat_toNat_of_lt (by omega)]
      simp [UB]; omega
    obtain ⟨x,y,z⟩ := ends.mem lf hl j hj
    have e := keep 0 (by decide)
    simp only [W,BitVec.add_zero] at e
    exact ⟨e.trans x,(keep 8 (by decide)).trans y,(keep 16 (by decide)).trans z⟩
  · intro i il ih
    rw [Twins.W,row i ih 24 (by decide),row i ih 32 (by decide)]
    exact zero i il ih

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link Packed

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def books := Setup.book 0 ++ (Setup.book 1 ++ (Setup.book 2 ++ Setup.book 3))

def offset (l : Fin 4) : Nat := match l.val with
  | 0 => 0 | 1 => 672 | 2 => 1600 | _ => 2272

def addr (l : Fin 4) := RO_SEARCH_F - 3136 + offset l

theorem books_length : books.length = 3136 := by
  simp only [books,List.length_append,Setup.book_length]; rfl

theorem addr_ok (l : Fin 4) :
    addr l % 8 = 0 ∧ 0x60000 ≤ addr l ∧ addr l + (Setup.book l).length ≤ MEMORY_BYTES := by
  rw [Setup.book_length]
  fin_cases l <;> decide

private theorem slice {a n z : Nat} {xs ys : List Byte} {s : MachineState}
    (h : DataAt xs a s) (ha : a+n = z) (hn : n%8 = 0)
    (part : xs.drop n = ys) : DataAt ys z s := by
  subst ys z
  intro i hi
  rw [List.length_drop] at hi
  have hw := h (n/8+i) (by omega)
  rw [show 8*(n/8+i) = n+8*i by omega,← Nat.add_assoc,← List.drop_drop] at hw
  exact hw

theorem loaded {body : List (BitVec 32)} {extra : List Byte} {s : MachineState}
    (he : extra.length ≤ 60640) (ha : extra.length%16 = 0)
    (h : DataAt (convertImage body (extra ++ books)).data
      (dataBase (convertImage body (extra ++ books))) s) (l : Fin 4) :
    DataAt (Setup.book l) (addr l) s := by
  have len : (extra ++ books).length = extra.length+3136 := by rw [List.length_append,books_length]
  obtain ⟨_,_,_,pos,_⟩ := Link.linked (conversions body) (extra ++ books) (by omega) (by omega)
  let a := dataBase (convertImage body (extra ++ books))
  change a+74624+(extra ++ books).length = RO_SEARCH_F at pos
  let pre := (Ntt.data ++ List.replicate 8 (0 : Byte)) ++ extra
  have size : pre.length = 74624+extra.length := by
    rw [List.length_append,List.length_append,List.length_replicate,Ntt.data_length]
  let rest := fTables ++ (offerBytes ++ verifyData)
  have tail : DataAt (books ++ rest) (RO_SEARCH_F - 3136) s := by
    apply slice (n := pre.length) h (by change a+pre.length = _; omega) (by omega)
    change (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ ((extra ++ books) ++ fTables)) ++
      (offerBytes ++ verifyData)).drop pre.length = _
    rw [← List.append_assoc (Ntt.data ++ _) (extra ++ books),
        ← List.append_assoc (Ntt.data ++ _) extra, List.append_assoc pre books fTables,
        List.append_assoc pre, List.drop_left,List.append_assoc]
  have atBook : DataAt (Setup.book l ++ (books.drop (offset l+(Setup.book l).length) ++ rest))
      (addr l) s := by
    apply slice (n := offset l) tail rfl (by fin_cases l <;> decide)
    have h0 : (Setup.book 0).length = 672 := rfl
    have h1 : (Setup.book 1).length = 928 := rfl
    have h2 : (Setup.book 2).length = 672 := rfl
    have h3 : (Setup.book 3).length = 864 := rfl
    have part : ∃ u v, books = u ++ (Setup.book l ++ v) ∧ u.length = offset l := by
      fin_cases l
      · exact ⟨[],_,rfl,rfl⟩
      · exact ⟨Setup.book 0,_,rfl,h0⟩
      · exact ⟨Setup.book 0 ++ Setup.book 1,Setup.book 3,by simp [books,List.append_assoc],by rw [List.length_append,h0,h1]; rfl⟩
      · exact ⟨Setup.book 0 ++ (Setup.book 1 ++ Setup.book 2),[],by simp [books,List.append_assoc],
          by rw [List.length_append,List.length_append,h0,h1,h2]; rfl⟩
    obtain ⟨u,v,eq,sz⟩ := part
    rw [eq,← sz,List.append_assoc,List.drop_left,← List.drop_drop,List.drop_left,List.drop_left,List.append_assoc]
  intro i hi
  have r := atBook i (by rw [List.length_append]; omega)
  rw [List.drop_append_of_le_length hi.le,List.take_append_of_le_length (by
    rw [List.length_drop]; have := Setup.book_length l; omega)] at r
  exact r

open Survive.Fold91.Trace.TopLoop (Sites)

def topArgs : List (BitVec 32) := [0x00ff31b7#32,0x25018193#32,0x00000613#32]
/-- Yukon R-e (idea: RKursatV, submission 9f8877ef): the walk's two exit slots jump to the dispatchers
D0/D8 in the lower search's old walk words; the word between them never runs. -/
def exhausted : List (BitVec 32) := Retry.slotCode

def bodyCode (rest : List (BitVec 32)) :=
  Setup.programSg ++ (callCode ++ (Fold91.Trace.TopLoop.code ++
    (topArgs ++ (topBody ++ (Sr.C18.sgWalk ++ (hopCode2 ++ (exhausted ++ rest)))))))

structure At (im : Image) (sp : Word) (cl : Prop := Clipped.Installed im) : Prop where
  folds : SavedAt im
  search : Twins.SearchAt im sp cl
  init : CodeAt im 0x3010 Setup.programSg
  call : CodeAt im 0x3090 callCode
  cache : CodeAt im 0x30c0 Fold91.Trace.TopLoop.code
  args : CodeAt im 0x3124 topArgs
  top : CodeAt im 0x3130 topBody
  walk : CodeAt im 0x31dc Sr.C18.sgWalk
  hop : CodeAt im 0x3414 hopCode2
  miss : CodeAt im 0x3418 exhausted

theorem At.rest {im : Image} {sp : Word} (h : At im sp) : CodeAt im 0x3134 callRest :=
  CodeAt.sub h.top 1 3 (by decide)

theorem At.pathHead {im : Image} {sp : Word} (h : At im sp) : CodeAt im 0x3140 pathHeadWords :=
  CodeAt.sub h.top 4 16 (by decide)

theorem At.hop106 {im : Image} {sp : Word} (h : At im sp) : CodeAt im 0x3384 Sr.C18.sgHopUp :=
  Sr.C18.code_at_eq (CodeAt.sub h.walk 106 1 (by decide)) (by decide)

theorem At.clear {im : Image} {sp : Word} (h : At im sp) : CodeAt im 0x31b0 Packed.clearCode :=
  CodeAt.sub h.top 32 3 (by decide)

theorem At.setup {im : Image} {sp : Word} (h : At im sp) : CodeAt im 0x31bc Setup.topCode :=
  Sr.C18.code_at_eq (CodeAt.sub h.top 35 8 (by decide)) (by decide)

theorem At.shared {im : Image} {sp : Word} (h : At im sp) (disp : CodeAt im 0x266c dispCode2)
    (hidx : CodeAt im 0x3fbc indexSubCode) (hpub : CodeAt im 0x36e8 pubSubCode) (hS : CodeAt im 0x3e18 Sr.Packed.sgS) : Shared im :=
  ⟨Sr.C18.walk_sg h.walk (CodeAt.sub h.folds.hole 180 24 (by decide)) h.search.stub hidx hpub hS,loop_back_disp2 h.hop disp,h.miss,
    fun _ hp => Sr.C18.reentry_sg h.search.retry.entry h.search.tr2 hp⟩

theorem At.ranksTail {im : Image} {sp : Word} (h : At im sp) : CodeAt im 0x3180 ranksTailWords :=
  CodeAt.sub h.top 20 12 (by decide)

theorem At.turnPatch {im : Image} {sp : Word} (h : At im sp) : CodeAt im 0x28b0 Setup.turnPatchSg := by
  have r := CodeAt.sub h.folds.bank 109 15 (by decide)
  rwa [show (Fold91.Trace.Compact.signBank.drop 109).take 15 = Setup.turnPatchSg by decide] at r

theorem At.gridHole13 {im : Image} {sp : Word} (h : At im sp) : CodeAt im 0x3054 Setup.gridHole13 := by
  have r := CodeAt.sub h.init 17 13 (by decide)
  rwa [show (Setup.programSg.drop 17).take 13 = Setup.gridHole13 by decide] at r

section
variable (resume batch : List (BitVec 32)) (main fail win : BitVec 32)
    (rest : List (BitVec 32)) (extra : List Byte)

def image := savedImage resume batch main fail win (bodyCode rest) (extra ++ books)

theorem length : (bodyCode rest).length = 261+rest.length := by
  simp only [bodyCode,List.length_append,Sr.C18.sgWalk_length,show hopCode2.length = 1 from rfl,
    show Fold91.Trace.TopLoop.code.length = 25 from rfl,show topArgs.length = 3 from rfl,
    show exhausted.length = 3 from rfl,show Setup.programSg.length = 32 from rfl,
    show callCode.length = 12 from rfl,show topBody.length = 43 from rfl]
  omega

theorem size (space : resume.length+batch.length = 53) :
    (image resume batch main fail win rest extra).byteSize = 138804 + 4*rest.length + extra.length := by
  rw [image,saved_size _ _ _ _ _ _ _ space,length,List.length_append,books_length]; omega

theorem valid (space : resume.length+batch.length = 53) (he : extra.length ≤ 60640)
    (ha : extra.length%16 = 0) (hb : 138804 + 4*rest.length + extra.length < MAX_PROGRAM_BYTES) :
    (image resume batch main fail win rest extra).Valid ⟨2753⟩ layout69 := by
  apply saved_valid _ _ _ _ _ _ _ space <;> rw [List.length_append,books_length]
  · omega
  · omega
  rw [length]; omega

theorem linked (space : resume.length+batch.length = 53) (hb : 1816+rest.length < 2^32) :
    let im := image resume batch main fail win rest extra
    (∀ {cl : Prop}, cl → At im (fallbackSort offerPre) cl) ∧ Left.Marked im ∧ Guard.PreBlocks im ∧ CodeAt im 0x2414 Guard.pickCode ∧
    CodeAt im Sr.UO.startPC [main] ∧ CodeAt im outPC [fail] ∧ CodeAt im 0x26d0 [win] ∧
    CodeAt im 0x3424 rest := by
  obtain ⟨folds,search,mark,guard,pick,enter,stop,ok,code⟩ :=
    saved_link resume batch main fail win (bodyCode rest) (extra ++ books) space (by rw [length]; omega)
  unfold bodyCode at code
  obtain ⟨init,q⟩ := Fold91.split_code code
  obtain ⟨call,q⟩ := Fold91.split_code q
  obtain ⟨cache,q⟩ := Fold91.split_code q
  obtain ⟨args,q⟩ := Fold91.split_code q
  obtain ⟨top,q⟩ := Fold91.split_code q
  obtain ⟨walk,q⟩ := Fold91.split_code q
  obtain ⟨hop,q⟩ := Fold91.split_code q
  obtain ⟨miss,tail⟩ := Fold91.split_code q
  exact ⟨fun hcl => ⟨folds,search hcl,init,call,cache,args,top,walk,hop,miss⟩,mark,guard,pick,enter,stop,ok,tail⟩

end

open ShrincsGolfCandidate.S2795.Machine.Specs

def writes (J : Job) := (UB,UB+128) :: Twins.writes J

theorem keep_offer {s t : MachineState} {J : Job} (v : J.Valid)
    (a : OfferFix J.U s) (fr : MemEqOutside (Twins.writes J) s t) :
    OfferFix J.U t := by
  have lo := v.low
  have hi := v.high
  have b := J.d.bounds
  have lim : 0x100000 ≤ MS_TAB_END := by decide
  have read (k : Nat) (h : k = 0 ∨ k = 8 ∨ k = 48 ∨ k = 56 ∨ k = 96 ∨ k = 104) :
      ub t k = ub s k := by
    apply fr
    rw [bv_ofNat_toNat_of_lt (by unfold UB; omega)]
    simp [Twins.writes,Job.writes,rootRange,Twins.ranges,Twins.cell,stateAddr,UB]; omega
  obtain ⟨ro,tab,clip⟩ := Job.readonly_frame a fr (by
    simp [Twins.writes,Job.writes,rootRange,Twins.ranges,Twins.cell,stateAddr,UB,WDp.Dual.metaBase] at hi ⊢
    omega)
  exact ⟨(read _ (by decide)).trans a.hd,(read _ (by decide)).trans a.tree,
    (read _ (by decide)).trans a.z6,(read _ (by decide)).trans a.z7,
    (read _ (by decide)).trans a.cr,(read _ (by decide)).trans a.m,a.addr,ro,tab,clip⟩

theorem search_run_fixed {im : Image} {s : MachineState} {J : Job} (hc : At im 0x3500)
    (disp : CodeAt im 0x266c dispCode2) (hidx : CodeAt im 0x3fbc indexSubCode)
    (hpub : CodeAt im 0x36e8 pubSubCode) (hS : CodeAt im 0x3e18 Sr.Packed.sgS) (sel : Twins.Sel im) (pc : s.pc = 0x3010)
    (v : J.Valid) (lower : J.d.layer.val < 3) (hd : J.d = Setup.plan J.d.layer J.d.tree)
    (reg : s.getReg .x3 = W (addr J.d.layer)) (read : DataAt (Setup.book J.d.layer) (addr J.d.layer) s)
    (a : Parent s J.U) (ends : StagedEnds J.d s J.ends)
    (sp : s.getReg .x2 = W J.F) (tree : s.getReg .x12 = W J.d.tree) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k)
      (8+Setup.costSg J.d.layer.val+18 + (Twins.initCost J.d + Twins.budget J))
      fun t y c => OfferFix J.U t ∧ MemEqOutside (writes J) s t ∧ Twins.ResultAt J t y ∧
        c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
        c.cycles + 104532 ≤ SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  obtain ⟨al,lo,hi⟩ := addr_ok J.d.layer
  obtain ⟨u,ru,pu,gu,mu,rows,empty,x,y,num⟩ := Setup.prepareSg hc.turnPatch hc.init pc J.d.layer J.d.tree al lo hi reg read
  rw [← hd] at mu rows empty x y
  have parent : Parent u J.U := by
    obtain ⟨ro,tab,clip⟩ := a.frame mu (by
      have := J.d.bounds
      simp [WDp.Dual.metaBase]; omega)
    exact ⟨(gu _ (by decide)).trans a.header,(gu _ (by decide)).trans a.tree,
      (gu _ (by decide)).trans a.carry,(gu _ (by decide)).trans a.metadata,a.addr,ro,tab,clip⟩
  have nn : u.getReg .x30 = W J.n := by rw [(v.caps lower).1]; exact num
  obtain ⟨w,rw',pw,mw,arg⟩ := input (J:=J) ⟨hc.call,hc.rest,sel.initSite⟩ pu (lower_ult ((gu _ (by decide)).trans sp) (by have := v.below; omega)) parent nn rows (Setup.staged ends mu)
    ((gu _ (by decide)).trans sp) ((gu _ (by decide)).trans tree) x y empty
  have run := Twins.clear_search sel hc.search (hc.shared disp hidx hpub hS) hc.hop106 hc.clear hc.setup v lower pw arg
  refine SimRun.conseq (SimRun.steps_then (ru.trans rw') run) le_rfl ?_
  rintro t y c ⟨c',⟨mem,exit,blocks,cyc⟩,_,rfl⟩ _
  refine ⟨keep_offer v arg.fix mem,?_,exit,by simpa only [ExecCost.add,Nat.zero_add] using blocks,?_⟩
  · intro p out
    rw [mem p (fun r hr => out r (List.mem_cons_of_mem _ hr)),mw p (by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact out _ (List.mem_cons_self ..)),mu p (by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact out _ (by simp [writes,Twins.writes,Job.writes]))]
  · have := Setup.costSg_bound J.d.layer.isLt
    simp only [ExecCost.add]; omega

theorem search_run {im : Image} {s : MachineState} {J : Job} (hc : At im 0x3500)
    (disp : CodeAt im 0x266c dispCode2) (hidx : CodeAt im 0x3fbc indexSubCode)
    (hpub : CodeAt im 0x36e8 pubSubCode) (hS : CodeAt im 0x3e18 Sr.Packed.sgS) (sel : Twins.Sel im) (pc : s.pc = 0x3010)
    (v : J.Valid) (lower : J.d.layer.val < 3) (hd : J.d = Setup.plan J.d.layer J.d.tree)
    (reg : s.getReg .x3 = W (addr J.d.layer)) (read : DataAt (Setup.book J.d.layer) (addr J.d.layer) s)
    (a : Parent s J.U) (ends : StagedEnds J.d s J.ends)
    (sp : s.getReg .x2 = W J.F) (tree : s.getReg .x12 = W J.d.tree) :
    SimRun im s (fullUP J.ctx J.judge (htShape J.d.layer) J.k)
      (8+Setup.costSg J.d.layer.val+18 + (Twins.initCost J.d + Twins.budget J))
      fun t y c => MemEqOutside (writes J) s t ∧ Twins.ResultAt J t y ∧
        c.blocks ≤ (htShape J.d.layer).lazyHard (fun _ => 1) J.k + mTop J.d.layer ∧
        c.cycles + 104532 ≤ SFit.lists J.d.layer + (130+104)*mTop J.d.layer + 14*13000 := by
  exact (search_run_fixed hc disp hidx hpub hS sel pc v lower hd reg read a ends sp tree).conseq le_rfl
    (fun _ _ _ post _ => post.2)

theorem top_entry_s {im : Image} {s : MachineState} {tree a : Nat} {ends : List (List Node)}
    (hc : At im 0x3500) (hp : s.pc = 0x3130) (sp : 0xfa0000 ≤ (s.getReg .x2).toNat)
    (al : a%8 = 0) (lo : 0x60000 ≤ a) (hi : a+(Setup.book 3).length ≤ MEMORY_BYTES)
    (reg : s.getReg .x3 = W a) (h : DataAt (Setup.book 3) a s)
    (word : s.getReg .x12 = W tree) (e : StagedEnds Setup.d3.top s ends) :
    ∃ v, Steps im s 1630459 1630459 v ∧ v.pc = 0x31dc ∧ v.getReg .x1 = 0x3388 ∧
      Setup.Entered s v tree ends := by
  have jmp : CodeAt im 0x3130 [0xee1ff06f#32] := CodeAt.sub hc.top 0 1 (by decide)
  have j1 : Steps im s 1 1 (s.setPC 0x3010#64) := by
    have q := jump jmp 0x1ffee0#21 rfl hp
    rwa [show ((0x3130 : Word) + signExtend21 0x1ffee0#21) = 0x3010#64 by decide] at q
  have clear : CodeAt im 0x31b0 Packed.clearCode := CodeAt.sub hc.top 32 3 (by decide)
  have last : CodeAt im (0x31b0+12) Setup.topCode := CodeAt.sub hc.top 35 8 (by decide)
  obtain ⟨u,ru,pu,gu,mu,rows,empty,x,y,_⟩ := Setup.prepareSg (s := s.setPC 0x3010#64) hc.turnPatch hc.init rfl 3 0 al lo hi
    (by rw [MachineState.getReg_setPC]; exact reg) (fun i hi => by rw [MachineState.getMem_setPC]; exact h i hi)
  have cost' := Setup.top_bounds_sg
  change Steps im (s.setPC 0x3010#64) (8+Setup.costSg 3) (8+Setup.costSg 3) u at ru
  rw [cost'] at ru
  have ru' : Steps im s 10877 10877 u := j1.trans ru
  have g2 : u.getReg .x2 = s.getReg .x2 := (gu _ (by decide)).trans MachineState.getReg_setPC
  have g12 : u.getReg .x12 = s.getReg .x12 := (gu _ (by decide)).trans MachineState.getReg_setPC
  obtain ⟨v0,rv0,pv0,gv0,mv0⟩ := call_top hc.call pu (by rw [g2]; exact sp)
  obtain ⟨v,rv1,pv,x1,g1,m1⟩ := Sr.C18.hop_sg hc.hop106 pv0
  have gv : RegsPreserved [.x27,.x1] u v := fun r hr =>
    (g1 r (fun h => hr (by simp_all))).trans (gv0 r (fun h => hr (by simp_all)))
  obtain ⟨t,rt,pt,tx1,ent⟩ := Setup.top_entry_gen1 clear last word e
    ⟨u,ru',g2,g12,fun q hq => (mu q hq).trans MachineState.getMem_setPC,rows,empty,x,y,v,rv0.trans rv1,pv,x1,gv,
      fun a => (m1 a).trans (mv0 a)⟩
  exact ⟨t,rt,pt.trans (by decide),tx1,ent⟩

theorem top_run {im : Image} {s : MachineState} {tree m n : Nat} {ends : List (List Node)}
    {l r : Tr} {done : MachineState → Option (VT × VT) → Prop}
    (hc : At im 0x3500) (disp : CodeAt im 0x266c dispCode2)
    (hidx : CodeAt im 0x3fbc indexSubCode) (hpub : CodeAt im 0x36e8 pubSubCode) (hS : CodeAt im 0x3e18 Sr.Packed.sgS) (hp : s.pc = 0x3130)
    (sp : 0xfa0000 ≤ (s.getReg .x2).toNat) (reg : s.getReg .x3 = W (addr 3))
    (h : DataAt (Setup.book 3) (addr 3) s)
    (word : s.getReg .x12 = W tree) (e : StagedEnds Setup.d3.top s ends)
    (shape : htShape 3 = .join m n l r)
    (exits : TopE.HandlersB (TopE.topBudget-4) im 0x31dc s tree ends m n l r done) :
    SimRun im s (searchP (htCtx 3 tree ends) (htShape 3) (htHeight 3)) (SFit.lists 3)
      fun t z c => done t z ∧ (∀ p, z = some p → FitPair (htShape 3) p) ∧
        c.blocks ≤ 111744 ∧ c.cycles ≤ SFit.lists 3 := by
  obtain ⟨al,lo,hi⟩ := addr_ok 3
  have bound : l.hardAt+r.hardAt = 111744 := by
    have := TopE.room3.1
    rw [shape] at this
    exact this
  exact TopE.top_sim TopE.room3.1 shape
    ((TopE.ms_core_genW (hc.shared disp hidx hpub hS).walk (loop_back_disp2 hc.hop disp) (by omega)
      (top_entry_s hc hp sp al lo hi reg h word e) shape (by rw [bound]; decide) exits).mono
      (by unfold TopE.topBudget; omega) (fun _ _ _ _ _ res => res))

def parent (l : Fin 4) (tr lf cr : Nat) : Up :=
  ⟨l.val+1,tr,lf,cr,RO_META+128*(l.val+1)⟩

theorem parent_ok {l : Fin 4} {tr lf cr : Nat} (hl : l.val < 3)
    (le : lf < htN (l.val+1)) (carry : cr < htCarryT (l.val+1)) :
    UpOK (parent l tr lf cr) := by
  have hy : l.val+1 < 4 := by omega
  refine ⟨⟨Nat.zero_le _,hy⟩,?_,?_,?_⟩
  · exact lt_of_lt_of_le le ((by decide : ∀ i < 4, htN i ≤ 4096) _ hy)
  · exact lt_of_lt_of_le carry ((by decide : ∀ i < 4, htCarryT i ≤ 2^64) _ hy)
  · simp only [parent]; fin_cases l <;> decide

theorem split_shape (l : Fin 4) : ∃ m left right, htShape l = .join m (mTop l) left right := by
  fin_cases l <;> simp only [htShape,htHeight] <;> rw [shape,if_neg (by decide)] <;>
    exact ⟨_,_,_,rfl⟩

def price (l : Fin 4) := SFit.lists l + (130+104)*mTop l + 14*13000

def frame (d : WalkPlan) (F : Nat) :=
  (UB,UB+128) :: ([(0x1000,0x1060),(0x40000,d.rowEnd),(0x700000,d.limit)] ++
    rootRange F ++ Twins.ranges d)

private theorem fuel_bound {w x y z u p : Nat} (a : w + 130*x + y + 2000000 ≤ p)
      (b : z ≤ 1769481) (c : u ≤ 25961) : 8+u+18 + (z + (w + (y + 100000))) ≤ p := by
  calc
    _ ≤ 8+25961+18 + (1769481+(w+(y+100000))) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl c) le_rfl) (Nat.add_le_add b le_rfl)
    _ = w+y+(8+25961+18+1769481+100000) := by ac_rfl
    _ ≤ w + 130*x + y + 2000000 :=
      Nat.add_le_add (Nat.add_le_add (Nat.le_add_right _ _) le_rfl) (by decide)
    _ ≤ _ := a

theorem fuel {J : Job} (v : J.Valid) (hl : J.d.layer.val < 3) :
    8+Setup.costSg J.d.layer.val+18 + (Twins.initCost J.d + Twins.budget J) ≤ price J.d.layer := by
  exact fuel_bound (v.room hl) (Twins.init_cost v.plan hl) (Setup.costSg_bound J.d.layer.isLt)

theorem msU_run_fixed {im : Image} {s : MachineState} {l : Fin 4} {tree tr lf cr F : Nat}
    {ends : List (List Node)} (hc : At im 0x3500) (disp : CodeAt im 0x266c dispCode2)
    (hidx : CodeAt im 0x3fbc indexSubCode) (hpub : CodeAt im 0x36e8 pubSubCode) (hS : CodeAt im 0x3e18 Sr.Packed.sgS) (sel : Twins.Sel im) (pc : s.pc = 0x3010)
    (hl : l.val < 3) (le : lf < htN (l.val+1)) (carry : cr < htCarryT (l.val+1))
    (reg : s.getReg .x3 = W (addr l)) (read : DataAt (Setup.book l) (addr l) s)
    (a : Parent s (parent l tr lf cr)) (staged : StagedEnds (Setup.plan l tree) s ends)
    (sp : s.getReg .x2 = W F) (al : F%8 = 0) (lo : MS_TAB_END+64 ≤ F)
    (hi : F+144 ≤ WDp.Dual.metaBase) (below : F+144 ≤ 0xfa0000) (grid : 0xf91000 ≤ F) (word : s.getReg .x12 = W tree) :
    SimRun im s (fullUP (upCtx (htCtx l tree ends) (htHeight l) (l.val+1) tr lf)
      (accU (skipOK (l.val+1)) (l.val+1) cr) (htShape l) (htHeight l)) (price l)
      fun t y c => OfferFix (parent l tr lf cr) t ∧ MemEqOutside (frame (Setup.plan l tree) F) s t ∧ t.getReg .x2 = s.getReg .x2 ∧
        c.blocks ≤ (htShape l).lazyHard (fun _ => 1) (htHeight l) + mTop l ∧
        c.cycles + 104532 ≤ price l ∧
        match y with
        | none => t.pc = outPC ∧ t.getReg .x10 = 0
        | some (p,ans) => t.pc = 0x26d0 ∧ t.getReg .x10 = 1 ∧ PairAt t 0x60000 (htShape l) p ∧
            WDigs t ((decodeHWotsTarget (l.val+1) cr ans).getD []) (htL (l.val+1)) := by
  obtain ⟨m,left,right,eq⟩ := split_shape l
  let J : Job := ⟨Setup.plan l tree,parent l tr lf cr,ends,F,m,mTop l,left,right⟩
  have v : J.Valid := ⟨Setup.plan_valid l tree,eq,parent_ok hl le carry,al,lo,hi,below,grid⟩
  have run := search_run_fixed (J := J) hc disp hidx hpub hS sel pc v hl rfl reg read a staged sp word
  change SimRun im s (fullUP _ (test (Clipped.admitWord (l.val+1)) (l.val+1) cr) _ _) _ _ at run
  rw [layer_higher (l.val+1) (Nat.succ_ne_zero _) cr] at run
  refine SimRun.conseq run ?_ ?_
  · exact fuel v hl
  · rintro t y c ⟨fixed,mem,⟨stack,exit⟩,blocks,cyc⟩ _
    exact ⟨fixed,mem,stack.trans sp.symm,blocks,cyc,exit⟩

open ShrincsGolfCandidate.S2795.Scheme (seqM)

theorem At.sites {im : Image} {sp : Word} (h : At im sp) : Sites im :=
  ⟨Fold91.Trace.Compact.signSites h.folds.bank,h.folds.fold 3,h.folds.ret 3,h.folds.flush,h.folds.done⟩

shrincs_block topArgsBlock := symRun {} topArgs 0x3124#64 3

theorem top_args {im : Image} {s : MachineState} (hc : At im 0x3500) (pc : s.pc = 0x3124) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x3130 ∧ t.getReg .x3 = W (addr 3) ∧
      t.getReg .x12 = 0 ∧ t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_sound topArgsBlock hc.args s pc (by
    simp only [Result.obligs,topArgsBlock.res,Oblig.all]),rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem keep_book {s t : MachineState} (h : DataAt (Setup.book 3) (addr 3) s)
    (fr : MemEqOutside (Fold91.Trace.TopLoop.rows 0) s t) :
    DataAt (Setup.book 3) (addr 3) t := by
  intro i hi
  rw [fr, h i hi]
  have bound := (addr_ok 3).2.2
  rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at bound; omega)]
  change ∀ r ∈ [(0xd4000,0xdb3e0),(0x100000,0x6fe5d0),(0x1000,0x1060),(0x3600,0x38d0)],
    addr 3 + 8*i < r.1 ∨ r.2 ≤ addr 3 + 8*i
  have ha : addr 3 = 0xff3250 := rfl
  simp [ha]; omega

theorem cache_run {im : Image} {s : MachineState} {co : List Nat} (hc : At im 0x3500) (init : CodeAt im Fold91.Trace.SharedInit.initPC Fold91.Trace.SharedInit.whole) (pc : s.pc = 0x30c0)
    (start : Fold91.Trace.TopLoop.Starts co s) (ro : Survive.RodataAt s)
    (read : DataAt (Setup.book 3) (addr 3) s) :
    SimRun im s (seqM (fun j => Sparse.leafM j co) (htN 3) 0) (12585569+3) fun t ys k =>
      t.pc = 0x3130 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = W (addr 3) ∧
      t.getReg .x12 = 0 ∧ DataAt (Setup.book 3) (addr 3) t ∧
      MemEqOutside (Fold91.Trace.TopLoop.rows 0) s t ∧ StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧
      Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      (∀ b ≥ 56, (t.getMem (W (SFit.cacheEnd-8))).getLsbD b = false) ∧
      k = ⟨12585572,62887064,380688,380688⟩ := by
  refine (Fold91.Trace.TopLoop.run hc.sites init hc.cache rfl pc start (Fold91.loaded ro 3)).then_steps_var ?_
  rintro u ys k ⟨pu,sp,m,e,c,pad,rfl⟩ _
  obtain ⟨t,run,pt,a,b,stack,mem⟩ := top_args hc pu
  have frame : MemEqOutside (Fold91.Trace.TopLoop.rows 0) s t :=
    fun p h => (mem p).trans (m p h)
  refine ⟨3,3,t,le_rfl,run,pt,stack.trans sp,a,b,keep_book read frame,frame,⟨?_,?_⟩,
    c.keep (fun p _ _ => mem p),?_,rfl⟩
  · intro i hi
    exact (e.2 i hi).1
  · intro i hi j hj
    have root := (e.2 i hi).2 j hj
    simp only [NodeAt,mem]
    exact root
  · intro i hi
    rw [mem]; exact pad i hi

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower

namespace ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2769.Scheme
open Survive Survive.Link Packed

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open OracleComp ShrincsGolfCandidate.S2795.Machine.Specs

def route (stop : BitVec 32) (rest : List (BitVec 32)) := stop :: rest

theorem routed {im : Image} {stop : BitVec 32} {rest : List (BitVec 32)}
    {sp : Word} (_hc : At im sp) (tail : CodeAt im 0x3424 (route stop rest)) :
    CodeAt im 0x3424 [stop] ∧ CodeAt im 0x3428 rest := by
  change CodeAt im 0x3424 ([stop] ++ rest) at tail
  exact Fold91.split_code tail

theorem top_route {im : Image} {sp : Word} (hc : At im sp) (disp : CodeAt im 0x266c dispCode2)
    (hidx : CodeAt im 0x3fbc indexSubCode) (hpub : CodeAt im 0x36e8 pubSubCode) (hS : CodeAt im 0x3e18 Sr.Packed.sgS)
    {s : MachineState} {tree : Nat}
    {ys : List (List Node)} {m n : Nat} {l r : Tr} (top : s.getReg .x2 = 0xfa0000#64) :
    ∀ {v u : MachineState} {h : HalfP}, Setup.Entered s v tree ys →
      Top.LazyReady 0x31dc Setup.d3 ys m n l r v u h →
      ∃ a k, Steps im u k k a ∧ k ≤ 6 ∧ TopE.Routed 0x3428 u a h := by
  intro v u h entered ready
  have link := hc.search.retry
  have sh : Shared im := hc.shared disp hidx hpub hS
  have sp : u.getReg .x2 = 0xfa0000#64 := ready.stack.trans (entered.sp.trans top)
  have exit := ready.exit
  cases eq : h.q with
  | nil =>
    rw [eq] at exit
    obtain ⟨a,run,pa,x,y,g,mm⟩ := Retry.miss_top link sh exit sp
    exact ⟨a,6,run,le_rfl,⟨pa,fun r hr => g r (fun h => hr (List.mem_cons_of_mem _ h)),mm,
      by rw [eq]; exact ⟨x,y⟩⟩⟩
  | cons p q =>
    rw [eq] at exit
    obtain ⟨a,run,pa,g,mm⟩ := Retry.accept_top link sh exit.1 sp
    refine ⟨a,4,run,by decide,⟨pa,fun r hr => g r (fun h => hr (by simp at h; simp [h])),mm,?_⟩⟩
    rw [eq]
    exact ⟨(g _ (by decide)).trans exit.2.1,(g _ (by decide)).trans exit.2.2⟩

def searchFrame := [(0x1000,0x1060),(0x40000,0x100000),(0x700000,0xfa0000)]

def Driver (im : Image) (sp : Word) : Prop :=
  ∀ (u : MachineState) (ys : List (List Node)) (m n : Nat) (l r : Tr),
    htShape 3 = .join m n l r → u.getReg .x2 = sp →
    TopE.Continuation im 0x31dc 0x3428 u 0 ys m n l r
      (fun t z => TopE.Picked 0x3424 sp t z ∧ MemEqOutside searchFrame u t)

def Scatter (im : Image) (s : MachineState) (seed : BitVec 128) (steps : Nat) :=
  SimRun im s (coefsM seed 3 0) steps fun a co c =>
    a.pc = 0x30c0 ∧ a.getReg .x2 = s.getReg .x2 ∧ MemEqOutside (SFit.treeFrame 3 false) s a ∧
    Fold91.Trace.TopLoop.Starts co a ∧ Survive.RodataAt a ∧ DataAt (Setup.book 3) (addr 3) a ∧
    c.cycles + 62887064 ≤ SFit.fresh 3 ∧ c.blocks ≤ 166

theorem leaves_run {im : Image} {s : MachineState} {seed : BitVec 128} {steps : Nat}
    (hc : At im 0x3500) (init : CodeAt im Fold91.Trace.SharedInit.initPC Fold91.Trace.SharedInit.whole) (pre : Scatter im s seed steps) :
    SimRun im s (Sparse.leavesM seed) (steps+(12585569+3)) fun t ys k =>
      t.pc = 0x3130 ∧ t.getReg .x3 = W (addr 3) ∧ t.getReg .x12 = 0 ∧
      DataAt (Setup.book 3) (addr 3) t ∧ StagedEnds Setup.d3.top t (ys.map Prod.fst) ∧
      Fold91.Trace.TopLoop.CacheAt t (ys.map Prod.snd) ∧
      SFit.treePost 3 false s t k.cycles ∧ k.blocks ≤ 380854 := by
  unfold Sparse.leavesM
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat pre ?_
  rintro a co c ⟨pc,sp,fr,st,ro,read,cap,b⟩ _
  refine (cache_run hc init pc st ro read).conseq le_rfl ?_
  rintro t ys k ⟨p,stack,x,y,h,m,e,save,_,rfl⟩ _
  refine ⟨p,x,y,h,e,save,⟨stack.trans sp,cap,fr.trans (m.mono ?_)⟩,Nat.add_le_add_right b 380688⟩
  intro z hz
  simp [Fold91.Trace.TopLoop.rows,Fold91.Trace.TopLoop.dst,Fold91.Trace.slab,
    Fold91.Trace.isTop,Fold91.chRng,SFit.treeFrame] at hz ⊢
  omega

theorem tree_run {im : Image} {s : MachineState} {seed : BitVec 128} {steps : Nat}
    {stop : BitVec 32} {rest : List (BitVec 32)}
    (hc : At im 0x3500) (init : CodeAt im Fold91.Trace.SharedInit.initPC Fold91.Trace.SharedInit.whole)
    (disp : CodeAt im 0x266c dispCode2) (hidx : CodeAt im 0x3fbc indexSubCode)
    (hpub : CodeAt im 0x36e8 pubSubCode) (hS : CodeAt im 0x3e18 Sr.Packed.sgS) (tail : CodeAt im 0x3424 (route stop rest))
    (top : s.getReg .x2 = 0xfa0000#64)
    (pre : Scatter im s seed steps) (driver : Driver im (s.getReg .x2)) :
    SimRun im s (Sparse.treeM searchP seed) (steps+(12585569+3)+SFit.lists 3) fun t z c =>
      TopE.Picked 0x3424 (s.getReg .x2) t z.1.top ∧
      (∀ p, z.1.top = some p → FitPair (htShape 3) p) ∧ Fold91.Trace.TopLoop.CacheAt t z.2 ∧
      MemEqOutside (SFit.treeFrame 3 false ++ searchFrame) s t ∧
      c.blocks ≤ 492598 ∧ c.cycles ≤ SFit.layer 3 := by
  unfold Sparse.treeM
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat (leaves_run hc init pre) ?_
  rintro u ys k ⟨pc,x,y,h,e,save,⟨stack,cap,fr⟩,blocks⟩ _
  obtain ⟨m,l,r,shape⟩ := split_shape 3
  have exits := (driver u (ys.map Prod.fst) m _ l r shape stack).handlersB
    (top_route hc disp hidx hpub hS (stack.trans top)) shape
  have run := (top_run hc disp hidx hpub hS pc (by rw [stack,top]; decide) x h y e shape exits).map
    (fun p => (TreeOut.mk p,ys.map Prod.snd))
  rw [map_eq_bind_pure_comp] at run
  refine run.conseq le_rfl ?_
  rintro t z c ⟨p,⟨⟨picked,mem⟩,fit,count,cyc⟩,rfl⟩ _
  refine ⟨picked,fit,save.keep ?_,?_,Nat.add_le_add blocks count,
    (Nat.add_le_add cap cyc).trans (le_max_left _ _)⟩
  · intro a lo hi
    apply mem
    change a.toNat < 0x6fe5d0 at hi
    simp [searchFrame]; omega
  · intro a out
    rw [mem a (fun r hr => out r (List.mem_append_right _ hr))]
    exact fr a (fun r hr => out r (List.mem_append_left _ hr))

end ShrincsGolfCandidate.S2769.Machine.Sr.UO.Retry.Lower
