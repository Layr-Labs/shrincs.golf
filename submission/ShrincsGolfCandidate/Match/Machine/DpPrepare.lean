-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 (Yukon, two unpack passes): the 1050 table words arrive unpacked, so the prefix step only sets the cursor and the constant scratch row.
import ShrincsGolfCandidate.Match.Machine.DpSchedule


namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


variable {im : Image} {s t : MachineState}

def Blank (s : MachineState) :=
  ∀ q, 0xfe05f0 ≤ q → q < 0xff2970 → s.getMem (W q) = 0#64

theorem init_prefix (h : Schedule im) (hp : s.pc = 0x4edc) :
    ∃ u, Steps im s 6 6 u ∧ u.pc = 0x4ef4 ∧
      u.getReg .x9 = W 0xff4a40 ∧ u.getReg .x11 = W (scratch 0) ∧
      u.getMem (W (scratch 0)) = 1#64 ∧
      MemEqOutside [(scratch 0,scratch 0+8)] s u := by
  have hc : CodeAt im 0x4edc contCode := CodeAt.sub h.prepare 3 6 (by decide)
  have st := symRun_sound prepareBlock hc s hp (by simp only [prepareBlock.res,Result.obligs,Oblig.all])
  let u := prepareBlock.res.toState s
  refine ⟨u,st,rfl,rfl,rfl,?_,?_⟩
  · rw [show u = prepareBlock.res.st.toState s (prepareBlock.res.pc.eval s) from rfl,
        SymState.toState_getMem]
    rfl
  · change MemEqOutside _ s (prepareBlock.res.st.toState s (prepareBlock.res.pc.eval s))
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [prepareBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    subst kv
    have out := hb _ (List.mem_cons_self ..)
    rintro rfl
    exact (by decide : ¬((W (scratch 0)).toNat < scratch 0 ∨
      scratch 0+8 ≤ (W (scratch 0)).toNat)) out

def Work (d e : Nat) (s t : MachineState) :=
  MemEqOutside [(scratch 1,scratch 11+3552),(d,e)] s t

theorem copy_prefix (h : Schedule im) (hp : s.pc = 0x4edc)
    (empty : Blank s) (ld : DataAt SigWindow.dst 0xff2970 s) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = 0x4ef4 ∧ t.getReg .x11 = W (scratch 0) ∧
      t.getReg .x9 = W 0xff4a40 ∧ (∀ w p, CellRow t w p 0) ∧
      Pad t ∧ DataAt SigWindow.dst 0xff2970 t ∧
      MemEqOutside [(scratch 0,scratch 0+8),(0xff2970,0xff4a40)] s t := by
  obtain ⟨t,su,tp,td,tr,u0,um⟩ := init_prefix h hp
  have pref : DataAt SigWindow.dst 0xff2970 t := by
    apply keep_data ld _ (by rw [SigWindow.dst_len];decide)
    intro x hx _
    exact um x (by simp [scratch];omega)
  have zero : ∀ q, 0xfe05f0 ≤ q → q < 0xff2970 →
      (q < scratch 0 ∨ scratch 0+8 ≤ q) → t.getMem (W q) = 0#64 := by
    intro q l v e
    rw [read_away um (by unfold MEMORY_BYTES;omega) e,empty q l v]
  refine ⟨_,su,tp,
    tr,td,?_,?_,pref,?_⟩
  · intro w p
    intro i hi
    rw [WDp.count,Nat.zero_sub]
    cases i with
    | zero => exact u0
    | succ i =>
      rw [zero _ (by unfold scratch;omega) (by unfold scratch;omega) (.inr (by omega))]
      rfl
  · intro k hk j hj l
    exact zero _ (by unfold scratch;omega) (by unfold scratch;omega) (by unfold scratch;omega)
  · intro x hx
    simp only [List.forall_mem_cons] at hx
    exact um x (by simpa using hx.1)

end ShrincsGolfCandidate.S2769.Machine.DpBoot
