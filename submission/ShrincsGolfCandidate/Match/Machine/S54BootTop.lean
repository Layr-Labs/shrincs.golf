-- Modified 2026-12-16 (Yukon, link A2): fold tables generated at boot; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
import ShrincsGolfCandidate.Match.Machine.S54BootLift
import ShrincsGolfCandidate.Match.Machine.S54BootNtt
import ShrincsGolfCandidate.Match.Machine.S54BootKg

/-! # Boot Synthesizer Top-Level Integration (`S54BootTop`)

Proves `boot_keygen_ok : Top.ProgOkP layout69 imgs .keygen` and `bootKgImg_valid` for
`bootKgImg := BootKg.bootKgImage (Survive.Keygen.program Survive.Keygen.continuation)`
(`10,580 B`; link A2: the fold table is generated at boot, `S54BootKg`) via direct post-`0x1000` `CodeAt` lifting
(`BootLift.codeAt_of_codeTailEq`) without modifying `KeygenTopOk.lean` or `SrAll.lean`.

Also provides `bootImages69` and `bootSgImg_valid` for `boot_overlay/`.

Fully proved and strict kernel typechecked.
-/

namespace ShrincsGolfCandidate.S2769.Machine.BootTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.BootLift
open ShrincsGolfCandidate.S2769.Machine.BootNtt
open ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolfCandidate.S2769.Machine.Survive.Keygen
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt)
open ShrincsGolfCandidate.S2769.Machine.Sr.TopE
open ShrincsGolfCandidate.S2769.Machine.Sr.Packed.Setup
open ShrincsGolfCandidate.S2795.Machine.TreeT (steps_run)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-! ### 1. Boot Keygen Image Properties -/

abbrev oldKgImage : Image := program continuation
def bootKgImg : Image := BootKg.bootKgImage oldKgImage

theorem bootKgImg_byteSize : bootKgImg.byteSize = 10580 :=
  BootKg.bootKgImage_byteSize keygen_extent.1

theorem bootKgImg_dataBase : dataBase bootKgImg = 0xfffe10 :=
  BootKg.bootKgImage_dataBase oldKgImage

theorem bootKgImg_valid : bootKgImg.Valid Red.Sizes69 layout69 := by
  refine ⟨bootKgImg_byteSize.trans_lt (by decide), ?_⟩
  unfold LayoutValid
  rw [bootKgImg_dataBase]
  decide

theorem bootKgImg_codeTailEq : CodeTailEq oldKgImage bootKgImg :=
  BootKg.bootKgImage_code_eq keygen_extent.1

/-! ### 2. CodeAt Lifting from `oldKgImage` to `bootKgImg` (`pc ≥ 0x1004`) -/

private theorem boot_tree_room :
    (searchBody (ending continuation)).length = 192 + (129 + continuation.length) ∧
    192 + (ending continuation).length ≤ MAX_PROGRAM_BYTES := by
  have hcont := continuation_room
  have hb := body_length (ending continuation)
  have he := ending_length continuation
  unfold MAX_PROGRAM_BYTES at hcont ⊢
  exact ⟨by omega, by omega⟩

private theorem boot_ntt_code : CodeAt bootKgImg 0x1004#64 Ntt.code :=
  codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide)
    (keygen_ntt_code (startCode ++ foldSetup ++ foldHeader)
      (foldNext ++ searchBody (ending continuation)) (book 3))

private theorem boot_start_code : CodeAt bootKgImg 0x13dc#64 startCode :=
  codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide)
    (tree_link (searchBody (ending continuation)) (book 3) boot_tree_room.2).2.1

private theorem boot_fold_link : FoldLink bootKgImg := by
  have hold := (tree_link (searchBody (ending continuation)) (book 3) boot_tree_room.2).2.2.1
  exact ⟨codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.setup,
    codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.header,
    codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.body,
    codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.tail⟩

private theorem boot_search_link : SearchLink (ending continuation) bootKgImg := by
  have hold := search_link (ending continuation) boot_tree_room.2
  exact ⟨codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.args,
    codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.setup,
    codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.walk,
    codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.empty,
    codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.next⟩

private theorem boot_result_link :
    CodeAt bootKgImg 0x2434#64 [0x2040006f#32] ∧ ResultAt bootKgImg ∧
    CodeAt bootKgImg 0x2638#64 continuation := by
  have hold := result_link continuation continuation_room
  refine ⟨codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.1,
    ⟨codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.2.1.gate,
     codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.2.1.zero,
     codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.2.1.args,
     codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.2.1.chain,
     codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.2.1.stores,
     codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.2.1.merge⟩,
    codeAt_of_codeTailEq bootKgImg_codeTailEq (by decide) hold.2.2⟩

private theorem boot_installed_and_tail :
    Select.Installed bootKgImg 0x2638#64 0x2438#64 ∧
    CodeAt bootKgImg 0x2958#64 Select.Fallback.keygenTail :=
  Select.install boot_result_link.2.2 ⟨BitVec.ofInt 21 (-720), rfl, rfl⟩

private theorem boot_route : Route bootKgImg 0x21ec#64 0x2638#64 :=
  ⟨boot_search_link.empty, 0x2040006f#32, 516#21, boot_result_link.1, rfl, rfl⟩

private theorem boot_table_ro : Table 0xfe4b30 := by
  have hd := (data_layout (searchBody (ending continuation)) (book 3)
    (by rw [top_bounds.2.2.2]) (by rw [top_bounds.2.2.2]; decide)).1
  change Table (dataBase (program continuation)) at hd
  rwa [keygen_extent.2.2] at hd

private theorem book_outside_allFrame : ∀ p : Word, 0xfff690 ≤ p.toNat →
    ∀ rng ∈ allFrame, p.toNat < rng.1 ∨ rng.2 ≤ p.toNat := by
  intro p hp
  simp only [allFrame, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  omega

/-! ### 3. Full Keygen Simulation & `boot_keygen_ok` -/

private theorem boot_kg_fuel :
    1135000 + leafSteps + (3 + SFit.lists 3) + 140 + 1 ≤ CYCLE_LIMIT := by decide

theorem boot_keygen_sim_bounded (imgs : Program → Image) (sk : SecretKey)
    (himg : imgs .keygen = bootKgImg) :
    ExecSim (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧
      e.compressions = blks ∧ e.cycles ≤ 1380000 + treeCycles + 1025)
      (Riscv.execute (imgs .keygen) CYCLE_LIMIT (initialState (Top.sub69 layout69 imgs) .keygen sk))
      (keygenIdealS searchP sk) := by
  rw [himg]
  let sub := Top.sub69 layout69 imgs
  let s := initialState sub .keygen sk
  obtain ⟨a, kb, cycb, hkb, hcycb, hboot, hapc, hax2, hant, hatab, habook, hapairs, halo, hahi⟩ :=
    BootKg.kg_boot_run sub sk rfl himg
  have hleaves := leaves_run boot_ntt_code boot_start_code boot_fold_link boot_table_ro
    hant hatab hapairs hapc hax2 (S2795.skSeedOf sk) halo hahi
  have hpref : SimRun bootKgImg s (htLeavesM (S2795.skSeedOf sk) 3 0 none) (1135000 + leafSteps)
      fun t lv c =>
        t.pc = 0x2134#64 ∧ t.getReg .x2 = BootNtt.W 0xfe4b30 ∧ DataAt (book 3) 0xfff690 t ∧
        Ends t lv.1 ∧ Cost c (1380000 + leafOwn) Survive.Keygen.leafBlocks := by
    refine (SimRun.steps_then hboot hleaves).conseq (Nat.add_le_add_right hkb _) ?_
    rintro t lv _ ⟨c, ⟨tpc, tsp, tmem, tends, tcost⟩, _, rfl⟩ _
    have tbook : DataAt (book 3) 0xfff690 t := by
      intro i hi
      have hbi : 0xfff690 + 8 * i < 2 ^ 64 := by rw [top_bounds.2.2.2] at hi; omega
      refine (tmem _ (book_outside_allFrame _ (by rw [bv_ofNat_toNat_of_lt hbi]; omega))).trans (habook i hi)
    refine ⟨tpc, tsp, tbook, tends, ?_⟩
    rcases tcost with ⟨tc1, tc2⟩
    refine ⟨?_, by simp only [ExecCost.add, Nat.zero_add]; exact tc2⟩
    simp only [ExecCost.add, Nat.zero_add]
    omega
  -- Top-tree search on bootKgImg using lifted SearchLink / Installed / Route
  have hruns : Select.Runs bootKgImg 0x2638#64 0x2958#64 (BootNtt.W 0xfe4b30) :=
    Select.Fallback.schedule_runs boot_installed_and_tail.2 Select.Fallback.keygen_jump
  have hchildren : Select.Children bootKgImg 0x2638#64 (BootNtt.W 0xfe4b30) :=
    Select.direct_children hruns
  have hexits : ∀ (u : MachineState) (ys : List (List Node)) (m n : Nat) (l r : Tr),
      htShape 3 = .join m n l r → u.getReg .x2 = BootNtt.W 0xfe4b30 →
      Handlers bootKgImg 0x21ec#64 u 0 ys m n l r (Picked 0x2438#64 (u.getReg .x2)) := by
    intro u ys m n l r shape sp
    have c := Select.continuation (fill := 0x21ec) (ys := ys) boot_installed_and_tail.1 hchildren shape sp
    have hcont : Sr.TopE.Continuation bootKgImg 0x21ec 0x2638 u 0 ys m n l r (Picked 0x2438#64 (u.getReg .x2)) := by
      constructor
      · intro v w a h p q entered ready route eq ok
        obtain ⟨t, j, k, run, price, pick, _⟩ := c.accept v w a h p q entered ready route eq ok
        exact ⟨t, j, k, run, price, by rw [sp]; exact pick⟩
      · intro v w a h entered ready route why
        exact (c.batch v w a h entered ready route why).mono le_rfl
          (fun _ _ _ _ _ res => ⟨by rw [sp]; exact res.1.1, res.2⟩)
    exact hcont.handlers boot_route shape
  have htree : SimRun bootKgImg s (htTreeS searchP (S2795.skSeedOf sk) 3 0)
      (1135000 + leafSteps + (3 + SFit.lists 3)) fun v out c =>
        Picked 0x2438#64 (BootNtt.W 0xfe4b30) v out.top ∧
        (∀ p, out.top = some p → FitPair (htShape 3) p) ∧
        c.blocks ≤ Survive.Keygen.leafBlocks + 111744 ∧
        c.cycles ≤ 1380000 + 130 * Survive.Keygen.leafBlocks + leafOwn + (3 + SFit.lists 3) := by
    unfold htTreeS
    refine SimRun.bind_flat hpref ?_
    rintro t lv c₁ ⟨tpc, tsp, tbook, tends, tcyc, tblks⟩ _
    obtain ⟨u, runArgs, pu, su, reg, word, data, staged⟩ :=
      search_args boot_search_link.args tpc tends tbook
    obtain ⟨m, n, l, r, shape⟩ : ∃ m n l r, htShape 3 = .join m n l r :=
      ⟨mMod 3 1, mTop 3, shape 3 312 8 1 0, shape 3 312 8 1 1, rfl⟩
    have core := ms_core (tree := 0) (a := 0xfff690)
      boot_search_link.setup boot_search_link.walk pu (by decide) (by decide)
      (by rw [top_bounds.2.2.2]; decide) reg data word staged shape
      (hexits u lv.1 _ _ _ _ shape (su.trans tsp))
    have sim := top_sim room3.1 shape core
    have hsearch : SimRun bootKgImg t (searchP (htCtx 3 0 lv.1) (htShape 3) (htHeight 3))
        (3 + SFit.lists 3) fun v z c => Picked 0x2438#64 (t.getReg .x2) v z ∧
          (∀ p, z = some p → FitPair (htShape 3) p) ∧ c.blocks ≤ 111744 ∧ c.cycles ≤ 3 + SFit.lists 3 := by
      refine steps_run runArgs (sim.conseq le_rfl ?_) le_rfl
      rintro v z c' ⟨picked, fit, blks, cyc⟩ _
      rw [su] at picked
      exact ⟨picked, fit, by simpa only [ExecCost.add, Nat.zero_add] using blks, Nat.add_le_add_left cyc 3⟩
    have hsearch_map := hsearch.map (fun p => (⟨p⟩ : TreeOut))
    rw [map_eq_bind_pure_comp] at hsearch_map
    refine hsearch_map.conseq le_rfl ?_
    rintro v out k ⟨p, ⟨picked, ok, hb, hc⟩, rfl⟩ _
    rw [tsp] at picked
    refine ⟨picked, ok, Nat.add_le_add tblks hb, Nat.add_le_add ?_ hc⟩
    exact tcyc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 130 tblks) _)
  -- Final pkChainM + ECALL halt
  have hfull : SimRun bootKgImg s (keygenIdealS searchP sk)
      (1135000 + leafSteps + (3 + SFit.lists 3) + 140) fun t pk c =>
        Finished bootKgImg t pk ∧ c.cycles ≤ 1380000 + treeCycles + 1024 := by
    unfold keygenIdealS
    refine SimRun.bind_flat htree ?_
    rintro t out c₁ ⟨hpkt, hok, _, hcyct⟩ _
    refine (result_run boot_result_link.2.1 t out.top hpkt hok).conseq le_rfl ?_
    rintro v pk k ⟨done, ck⟩ _
    refine ⟨done, Nat.add_le_add (hcyct.trans ?_) ck⟩
    unfold treeCycles
    omega
  refine hfull.halt boot_kg_fuel ?_
  rintro t pk c ⟨⟨hfetch, hexit, hret, hout⟩, hcy⟩ _
  refine ⟨hfetch, hexit, ?_, hout, rfl, Nat.add_le_add_right hcy 1⟩
  rw [hret]; rfl

theorem boot_keygen_ok (imgs : Program → Image) (himg : imgs .keygen = bootKgImg) :
    Top.ProgOkP layout69 imgs .keygen := by
  intro h sk
  let sub := Top.sub69 layout69 imgs
  have hcyc_room : 1380000 + treeCycles + 1025 < CYCLE_LIMIT := by decide
  have sim : ExecSim (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧
      e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
      (Riscv.execute (imgs .keygen) CYCLE_LIMIT (initialState sub .keygen sk))
      (keygenIdealS searchP sk) := by
    refine (boot_keygen_sim_bounded imgs sk himg).conseq ?_
    rintro e pk n _ ⟨he, ho, hb, hc⟩
    exact ⟨he, ho, hb, lt_of_le_of_lt hc hcyc_room⟩
  have ho := eval_run_output sub .keygen sk h
  have hb := eval_run_compressions sub .keygen sk h
  have hy := eval_run_cycles sub .keygen sk h
  have ha := hashCalls_run sub .keygen sk h
  obtain ⟨h1, h2, h3, h4⟩ := sim.eval h
  refine ⟨?_, (hb.trans h3).trans (ShrincsGolfCandidate.S2795.Machine.Base.compBlocks_map h _ _).symm,
    (ha.trans (sim.hashCalls_eq h)).trans (ShrincsGolfCandidate.S2795.Machine.Base.hashCalls_map h _ _).symm, hy ▸ h4⟩
  refine ho.trans ((if_pos h1).trans ?_)
  change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
  rw [evalWithAnswerFn_map]
  exact congrArg some h2

theorem boot_keygen_cycles (imgs : Program → Image) (himg : imgs .keygen = bootKgImg)
    (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h ((Top.sub69 layout69 imgs).run .keygen sk)).cycles ≤
      1380000 + treeCycles + 1025 := by
  refine le_trans (eval_run_cycles (Top.sub69 layout69 imgs) .keygen sk h).le ?_
  exact ((boot_keygen_sim_bounded imgs sk himg).eval h).2.2.2

/-! ### 4. Staged Boot Image Family -/

def bootImages69 (sg : Image) : Program → Image
  | .keygen => bootKgImg
  | .sign => sg
  | .verify => Survive.verifyImage

end ShrincsGolfCandidate.S2769.Machine.BootTop
