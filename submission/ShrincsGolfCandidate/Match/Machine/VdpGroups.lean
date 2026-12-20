-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): fold-tail and boot addresses -0x68, moved jumps re-encoded
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): the seed copy enters at the new takeRow and takes 8 steps
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): `table_rows`/`table_body` take `Zero` for rows 1..11; `table_body` keeps all twelve rows; `Zero.mono`, `zero_top`, `zero_of_row` (new).
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Verifier groups with one-word seeds.
import ShrincsGolfCandidate.Match.Machine.VdpPrepare

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000



variable {im : Image} {s u t : MachineState} {d e f w p : Nat}

theorem Work.keep (a : Work d e s t) {xs : List Byte} {b : Nat} (h : DataAt xs b s)
    (lo : 0xff2970 ≤ b) (hi : b+xs.length ≤ d) (lim : d ≤ MEMORY_BYTES) : DataAt xs b t := by
  apply keep_data h _ (by omega)
  intro x hx hy
  exact a x (by simp [scratch];omega)

theorem Work.base (a : Work d e s t) (h : CellRow s w p 0)
    (lo : 0xff2970 ≤ d) : CellRow t w p 0 := by
  intro i hi
  have x : (W (scratch 0 + 8*i)).toNat = scratch 0+8*i :=
    bv_ofNat_toNat_of_lt (by unfold scratch;omega)
  exact (a _ (by simp only [List.forall_mem_cons,x];exact
      ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)).trans (h i hi)

theorem Work.link (a : Work d e s u) (b : Work e f u t) (de : d ≤ e) (ef : e ≤ f) : Work d f s t := by
  intro x hx
  simp at hx
  exact (b x (by simp;omega)).trans (a x (by simp;omega))

theorem Work.initial (a : Work (d+8) e u t) (b : MemEqOutside [(d,d+8)] s u) (de : d+8 ≤ e) :
    Work d e s t := by
  intro x hx
  simp at hx
  exact (a x (by simp;omega)).trans (b x (by simp;omega))

/-- Yukon V-r: zero tails from a shorter bound, from the top, from a finished row. -/
theorem Zero.mono {s : MachineState} {m L L' : Nat} (z : Zero s m L) (h : L ≤ L') : Zero s m L' :=
  fun i h1 h2 => z i (by omega) h2

theorem zero_top {s : MachineState} {m L : Nat} (h : 444 ≤ L) : Zero s m L :=
  fun i h1 h2 => absurd h2 (by omega)

theorem zero_of_row {s : MachineState} {w p m L : Nat} (r : CellRow s w p m) (hw : 1 < w)
    (hL : dpDegree w p m < L) : Zero s m L := by
  intro i h1 h2
  rw [r i h2, count_outside hw p m i (by omega)]

theorem wp_zero (w p : Nat) : dpSpan w p 0 = 1 := by
  simp [dpSpan,dpDegree]

theorem block0 (w p : Nat) :
    dpPack w p (widths w p 11) = segment w p 0 ++ chunks w p 0 11 := by
  have a := chunks_pack w p 0 11
  rw [a]
  congr 1
  simp only [DpBoot.segment,DpBoot.last,widths,Nat.zero_sub,Nat.zero_min,List.replicate_zero,List.nil_append]
  rfl

theorem table_rows {code : List (BitVec 32)} {a : Word} {n : Nat}
    (h : Engine im) (hc : CodeAt im a code) (calls : ∀ i < 11, Call code a i w p (0+i))
    (hp : s.pc = 0x2f08) (ret : s.getReg .x1 &&& ~~~1#64 = a)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W 1) (b : CellRow s w p 0) (pad : Pad s)
    (zz : ∀ j < 11, Zero s (j+1) (4*quads w p j))
    (hw : 1 < w) (lim : w ≤ 54) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (du : d+8+n ≤ 0xffcf70) (len : (chunks w p 0 11).length = n) :
    ∃ t, Steps im s (8+groupCost w p 0 11) (8+groupCost w p 0 11) t ∧
      t.pc = addr a 33 ∧ t.getReg .x9 = W (d+8+n) ∧ Pad t ∧
      CellRow t w p 9 ∧ DataAt (dpPack w p (widths w p 11)) d t ∧ Work d (d+8+n) s t := by
  obtain ⟨u,su,up,u11,u9,ud,um⟩ := emit h hp ha hd (by rw [wp_zero];exact hn)
    b hw (by decide) ad dl (by rw [wp_zero];omega)
  rw [wp_zero] at su u9 um
  have ub : CellRow u w p 0 := by
    intro i hi
    rw [read_away um (by unfold MEMORY_BYTES scratch;omega) (.inl (by unfold scratch;omega))]
    exact b i hi
  have uz : Pad u := by
    intro j hj i hi hi'
    rw [read_away um (by unfold MEMORY_BYTES scratch;omega) (.inl (by unfold scratch;omega))]
    exact pad j hj i hi hi'
  obtain ⟨t,ut,tp,_,t9,tr,tz,td,tm⟩ :=
    rows h hc 11 calls (up.trans ret) u11 u9 ub uz
      (fun j hj => by
        simp only [Nat.zero_add]
        intro i h1 h2
        rw [read_away um (by unfold MEMORY_BYTES scratch;omega) (.inl (by unfold scratch;omega))]
        exact zz j hj i h1 h2) hw lim (by decide) (by omega) (by omega)
      (by rw [len];exact du)
  rw [len] at t9 tm
  have work : Work (d+8) (d+8+n) u t := tm
  have sz : (segment w p 0).length = 8 := by rw [segment_length hw,wp_zero]
  have old := work.keep ud (by omega) (by omega) (by unfold MEMORY_BYTES;omega)
  refine ⟨t,su.trans ut,tp,t9,tz,tr 9 (by decide) (by decide),?_,work.initial um (by omega)⟩
  rw [block0]
  exact joinData old td (by rw [sz]) (by rw [sz])


/-- `table_rows` with the eleven rows after the seed given as any row program `body`
(link P3: a counted loop followed by straight-line rows). -/
theorem table_body {a P : Word} {n G : Nat}
    (h : Engine im) (hp : s.pc = 0x2f08) (ret : s.getReg .x1 &&& ~~~1#64 = a)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W 1) (b : CellRow s w p 0) (pad : Pad s)
    (zz : ∀ j < 11, Zero s (j+1) (4*quads w p j))
    (hw : 1 < w) (lim : w ≤ 54) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (du : d+8+n ≤ 0xffcf70) (len : (chunks w p 0 11).length = n)
    (body : ∀ u : MachineState, u.pc = a → u.getReg .x11 = W (scratch 0) →
      u.getReg .x9 = W (d+8) → CellRow u w p 0 → Pad u → (∀ j < 11, Zero u (j+1) (4*quads w p j)) →
      ∃ t, Steps im u G G t ∧ t.pc = P ∧ RowGrp w p 0 11 (d+8) u t) :
    ∃ t, Steps im s (8+G) (8+G) t ∧
      t.pc = P ∧ t.getReg .x9 = W (d+8+n) ∧ Pad t ∧
      (∀ j ≤ 11, CellRow t w p j) ∧ DataAt (dpPack w p (widths w p 11)) d t ∧ Work d (d+8+n) s t := by
  obtain ⟨u,su,up,u11,u9,ud,um⟩ := emit h hp ha hd (by rw [wp_zero];exact hn)
    b hw (by decide) ad dl (by rw [wp_zero];omega)
  rw [wp_zero] at su u9 um
  have ub : CellRow u w p 0 := by
    intro i hi
    rw [read_away um (by unfold MEMORY_BYTES scratch;omega) (.inl (by unfold scratch;omega))]
    exact b i hi
  have uz : Pad u := by
    intro j hj i hi hi'
    rw [read_away um (by unfold MEMORY_BYTES scratch;omega) (.inl (by unfold scratch;omega))]
    exact pad j hj i hi hi'
  obtain ⟨t,ut,tp,t9,tr,tz,td,tm⟩ := body u (up.trans ret) u11 (by rw [u9]) ub uz
    (fun j hj i h1 h2 => by
      rw [read_away um (by unfold MEMORY_BYTES scratch;omega) (.inl (by unfold scratch;omega))]
      exact zz j hj i h1 h2)
  rw [len] at t9 tm
  have work : Work (d+8) (d+8+n) u t := tm
  have sz : (segment w p 0).length = 8 := by rw [segment_length hw,wp_zero]
  have old := work.keep ud (by omega) (by omega) (by unfold MEMORY_BYTES;omega)
  refine ⟨t,su.trans ut,tp,t9,tz,fun j hj => tr j (by omega) hj,?_,work.initial um (by omega)⟩
  rw [block0]
  exact joinData old td (by rw [sz]) (by rw [sz])


end ShrincsGolfCandidate.S2769.Machine.Vdp
