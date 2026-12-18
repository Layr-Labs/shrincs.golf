-- Modified 2026-12-17 (Yukon, X2: signer relink from 0x5114 on PR 1008): signer pcs at or after 0x5144 relinked; the 12 NOPs at 0x5114 and the 3 unused words at 0x52cc are dropped and the 15-word boot row/emit routine moves into the never-executed spare pickCode words at 0x2414 (as our link U3 on PR 1002).
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16 (Yukon, link P5): two sign boot routines moved into unreachable holes; base Yukon link P4 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P2): boot row calls of the signer tables run as two counted loops; base Yukon link P1 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
import ShrincsGolfCandidate.Match.Machine.DpPrepare

/-! # Assemble a full reflected table in its original location -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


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

theorem wp_zero (w p : Nat) : dpSpan w p 0 = 1 := by
  simp [dpSpan,dpDegree]

theorem block0 (w p : Nat) :
    dpPack w p (widths w p 11) = segment w p 0 ++ chunks w p 0 11 := by
  have a := chunks_pack w p 0 11
  rw [a]
  congr 1
  simp only [segment,last,widths,Nat.zero_sub,Nat.zero_min,List.replicate_zero,List.nil_append]
  rfl

theorem table_rows {code : List (BitVec 32)} {a : Word} {n : Nat}
    (h : Engine im) (hc : CodeAt im a code) (calls : ∀ i < 11, Call code a i w p (0+i))
    (hp : s.pc = 0x2430) (ret : s.getReg .x1 &&& ~~~1#64 = a)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W 1) (b : CellRow s w p 0) (pad : Pad s)
    (hw : 1 < w) (lim : w ≤ 54) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (du : d+8+n ≤ 0xffcf70) (len : (chunks w p 0 11).length = n) :
    ∃ t, Steps im s (19+groupCost w p 0 11) (19+groupCost w p 0 11) t ∧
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
    rows h hc 11 calls (up.trans ret) u11 u9 ub uz hw lim (by decide) (by omega) (by omega)
      (by rw [len];exact du)
  rw [len] at t9 tm
  have work : Work (d+8) (d+8+n) u t := tm
  have sz : (segment w p 0).length = 8 := by rw [segment_length hw,wp_zero]
  have old := work.keep ud (by omega) (by omega) (by unfold MEMORY_BYTES;omega)
  refine ⟨t,su.trans ut,tp,t9,tz,tr 9 (by decide) (by decide),?_,work.initial um (by omega)⟩
  rw [block0]
  exact joinData old td (by rw [sz]) (by rw [sz])


/-- `table_rows` with the eleven rows after the seed given as any row program `body`
(link P2: a counted loop followed by straight-line rows). -/
theorem table_body {a P : Word} {n G : Nat}
    (h : Engine im) (hp : s.pc = 0x2430) (ret : s.getReg .x1 &&& ~~~1#64 = a)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W d)
    (hn : s.getReg .x10 = W 1) (b : CellRow s w p 0) (pad : Pad s)
    (hw : 1 < w) (lim : w ≤ 54) (ad : d%8=0) (dl : 0xff4a40 ≤ d)
    (du : d+8+n ≤ 0xffcf70) (len : (chunks w p 0 11).length = n)
    (body : ∀ u : MachineState, u.pc = a → u.getReg .x11 = W (scratch 0) →
      u.getReg .x9 = W (d+8) → CellRow u w p 0 → Pad u →
      ∃ t, Steps im u G G t ∧ t.pc = P ∧ RowGrp w p 0 11 (d+8) u t) :
    ∃ t, Steps im s (19+G) (19+G) t ∧
      t.pc = P ∧ t.getReg .x9 = W (d+8+n) ∧ Pad t ∧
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
  obtain ⟨t,ut,tp,t9,tr,tz,td,tm⟩ := body u (up.trans ret) u11 (by rw [u9]) ub uz
  rw [len] at t9 tm
  have work : Work (d+8) (d+8+n) u t := tm
  have sz : (segment w p 0).length = 8 := by rw [segment_length hw,wp_zero]
  have old := work.keep ud (by omega) (by omega) (by unfold MEMORY_BYTES;omega)
  refine ⟨t,su.trans ut,tp,t9,tz,tr 9 (by decide) (by decide),?_,work.initial um (by omega)⟩
  rw [block0]
  exact joinData old td (by rw [sz]) (by rw [sz])

end ShrincsGolfCandidate.S2769.Machine.DpBoot
