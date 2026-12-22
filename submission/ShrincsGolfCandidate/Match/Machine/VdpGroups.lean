-- Modified 2026-12-21 (v234, row2: fuse paired rows with packed stores, encode the schedule, reuse rank cursors and delay the mask, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 -> 8,841 B, VF_OWN 256,911 -> 249,373, total 33,505.
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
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

theorem Work.link (a : Work d e s u) (b : Work f e u t) (de : d ≤ f) : Work d e s t := by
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


/-- The packed rows use a pointer comparison for their last branch.
The link register is preserved throughout the row group. -/
theorem group {lo b n : Nat} {pc : Word} (he : Engine im)
    (calls : ∀ i < n, Encoded (b+i) w p (lo+i))
    (room : ∀ i < n, d+(8*dpStart w p (lo+i+1) - 8*dpStart w p (lo+1))+3552 ≤ 0xffcf70)
    (hp : s.pc = 0x2b4c) (r : s.getReg .x11 = W (scratch lo)) (q : s.getReg .x9 = W d)
    (hs : Stream s) (h2 : s.getReg .x2 = ptr b) (h22 : s.getReg .x22 = ptr (b+n))
    (ra : s.getReg .x1 &&& ~~~1#64 = pc) (n0 : 0 < n) (ee : b+n ≤ 24)
    (h : CellRow s w p lo) (pad : Pad s)
    (zs : ∀ j < n, Zero s (lo+j+1) (2*Row2.pairs w p (lo+j+1))) (hw : 1 < w) (lim : w ≤ 54)
    (hk : lo+n ≤ 11) (ad : d%8=0) (dl : 0xff4a40 ≤ d) :
    ∃ t, Steps im s (groupCost w p lo n + 1) (groupCost w p lo n + 1) t ∧
      t.pc = pc ∧ t.getReg .x9 = W (d+(chunks w p lo n).length) ∧
      t.getReg .x2 = ptr (b+n) ∧ t.getReg .x7 = s.getReg .x7 ∧
      (∀ j, lo ≤ j → j ≤ lo+n → CellRow t w p j) ∧ Pad t ∧ DataAt (chunks w p lo n) d t ∧
      MemEqOutside [(scratch (lo+1),scratch (lo+n)+3552),(d,0xffcf70)] s t := by
  have fit : ∀ i < n, d+(chunks w p lo i).length+3552 ≤ 0xffcf70 := by
    intro i hi
    have eq := chunks_size w p lo i
    have l := room i hi
    omega
  obtain ⟨u,su,up,_,u9,u1,u2,u7,_,ur,uz,ud,um⟩ := rows he n calls fit hp r q hs h2 h22
    (by omega) ee le_rfl h pad zs hw lim hk ad dl
  rw [if_pos rfl] at up
  have ut := symRun_sound retBlock he.ret u up trivial
  refine ⟨_,su.trans ut,?_,u9,u2,u7,ur,uz,ud,um⟩
  change u.getReg .x1 &&& ~~~1#64 = _
  rw [u1,ra]

theorem seeded {b : Nat} {pc : Word} (he : Engine im)
    (calls : ∀ i < 11, Encoded (b+i) w p (0+i))
    (room : ∀ i < 11, d+8+(8*dpStart w p (0+i+1) - 8*dpStart w p (0+1))+3552 ≤ 0xffcf70)
    (hp : u.pc = 0x2b4c) (r : u.getReg .x11 = W (scratch 0)) (q : u.getReg .x9 = W (d+8))
    (hs : Stream s) (h2 : u.getReg .x2 = ptr b) (h22 : u.getReg .x22 = ptr (b+11))
    (ra : u.getReg .x1 &&& ~~~1#64 = pc) (ee : b+11 ≤ 24)
    (h : CellRow s w p 0) (pad : Pad s)
    (zs : ∀ j < 11, Zero s (j+1) (2*Row2.pairs w p (j+1))) (hw : 1 < w) (lim : w ≤ 54)
    (ad : d%8=0) (dl : 0xff4a40 ≤ d) (du : d+8 ≤ 0xffcf70)
    (um : MemEqOutside [(d,d+8)] s u) (seed : u.getMem (W d) = 1) :
    ∃ t, Steps im u (groupCost w p 0 11 + 1) (groupCost w p 0 11 + 1) t ∧
      t.pc = pc ∧ t.getReg .x9 = W (d+8+(chunks w p 0 11).length) ∧
      t.getReg .x2 = ptr (b+11) ∧ t.getReg .x7 = u.getReg .x7 ∧
      (∀ j ≤ 11, CellRow t w p j) ∧ Pad t ∧ DataAt (dpPack w p (widths w p 11)) d t ∧
      Work d 0xffcf70 s t := by
  have us := stream_keep hs (t:=u) (fun x hx => um x (by simp;omega))
  have ub : CellRow u w p 0 := by
    intro i hi
    rw [read_away um (by unfold MEMORY_BYTES scratch;omega) (.inl (by unfold scratch;omega))]
    exact h i hi
  have uz : Pad u := by
    intro j hj i hi hi'
    rw [read_away um (by unfold MEMORY_BYTES scratch;omega) (.inl (by unfold scratch;omega))]
    exact pad j hj i hi hi'
  have ud : DataAt (segment w p 0) d u := by
    apply emit_segment hw
    intro i hi
    rw [wp_zero] at hi
    rw [show i = 0 by omega]
    rw [WDp.count,Nat.zero_sub]
    exact seed
  obtain ⟨t,ut,tp,t9,t2,t7,tr,tz,td,tm⟩ := group he calls room hp r q us h2 h22 ra
    (by decide) ee ub uz (fun j hj i h1 h2 => by
      rw [read_away um (by unfold MEMORY_BYTES scratch;omega) (.inl (by unfold scratch;omega))]
      simp only [Nat.zero_add] at *
      exact zs j hj i h1 h2) hw lim (by decide) (by omega) (by omega)
  have work : Work (d+8) 0xffcf70 u t := tm
  have sz : (segment w p 0).length = 8 := by rw [segment_length hw,wp_zero]
  have old := work.keep ud (by omega) (by omega) (by unfold MEMORY_BYTES;omega)
  refine ⟨t,ut,tp,t9,t2,t7,fun j hj => tr j (by omega) hj,tz,?_,work.initial um du⟩
  rw [block0]
  exact joinData old td (by rw [sz]) (by rw [sz])

end ShrincsGolfCandidate.S2769.Machine.Vdp
