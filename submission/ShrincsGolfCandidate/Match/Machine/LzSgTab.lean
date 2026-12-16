import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.S54BootDp
-- Added 2026-12-16 (Yukon, packed data): the signer's data segment is stored packed and unpacked in place at startup; base hashsmasher420 PR 979, itself from matejbester PR 974.

/-! # The unpacked signer data is the mid and tail of the old data segment (`LzSgTab`)

The region unpacked by the signer's stage (`Lz.sgLzOut`, 20,832 bytes) is compared, piece by
piece in the kernel, with the tables it must hold: the four books, the F tables, the offer
limits, the two fold tables and the tail sections of the verifier data.  The result
`sg_data_match` is the hypothesis `hlz` of `BootDp.sg_boot_run` for the signer's old data.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.LzSgTab

open ShrincsGolf ShrincsGolf.Riscv
open Sr.UO.Retry

-- One kernel evaluation at a time (keeps the peak memory of this file at that of one piece).
set_option Elab.async false

/-- The two fold tables. -/
abbrev foldPair : List Byte := (dataSections.take 2).flatMap Prod.snd

/-- The sections after the four counting tables. -/
abbrev tailSecs : List Byte := (dataSections.drop 6).flatMap Prod.snd

theorem books_ok : Lz.bytesMatch Lower.books Lz.sgLzOut 0 = true := by decide +kernel

theorem fTables_ok : Lz.bytesMatch fTables Lz.sgLzOut 3136 = true := by decide +kernel

theorem offer_ok : Lz.bytesMatch offerBytes Lz.sgLzOut 4864 = true := by decide +kernel

theorem fold_ok0 : Lz.bytesMatch ((foldPair.drop (438 * 0)).take 438) Lz.sgLzOut (4896 + 438 * 0) = true := by
  decide +kernel
theorem fold_ok1 : Lz.bytesMatch ((foldPair.drop (438 * 1)).take 438) Lz.sgLzOut (4896 + 438 * 1) = true := by
  decide +kernel
theorem fold_ok2 : Lz.bytesMatch ((foldPair.drop (438 * 2)).take 438) Lz.sgLzOut (4896 + 438 * 2) = true := by
  decide +kernel
theorem fold_ok3 : Lz.bytesMatch ((foldPair.drop (438 * 3)).take 438) Lz.sgLzOut (4896 + 438 * 3) = true := by
  decide +kernel
theorem fold_ok4 : Lz.bytesMatch ((foldPair.drop (438 * 4)).take 438) Lz.sgLzOut (4896 + 438 * 4) = true := by
  decide +kernel
theorem fold_ok5 : Lz.bytesMatch ((foldPair.drop (438 * 5)).take 438) Lz.sgLzOut (4896 + 438 * 5) = true := by
  decide +kernel
theorem fold_ok6 : Lz.bytesMatch ((foldPair.drop (438 * 6)).take 438) Lz.sgLzOut (4896 + 438 * 6) = true := by
  decide +kernel
theorem fold_ok7 : Lz.bytesMatch ((foldPair.drop (438 * 7)).take 438) Lz.sgLzOut (4896 + 438 * 7) = true := by
  decide +kernel

theorem tail_ok0 : Lz.bytesMatch ((tailSecs.drop (3108 * 0)).take 3108) Lz.sgLzOut (8400 + 3108 * 0) = true := by
  decide +kernel
theorem tail_ok1 : Lz.bytesMatch ((tailSecs.drop (3108 * 1)).take 3108) Lz.sgLzOut (8400 + 3108 * 1) = true := by
  decide +kernel
theorem tail_ok2 : Lz.bytesMatch ((tailSecs.drop (3108 * 2)).take 3108) Lz.sgLzOut (8400 + 3108 * 2) = true := by
  decide +kernel
theorem tail_ok3 : Lz.bytesMatch ((tailSecs.drop (3108 * 3)).take 3108) Lz.sgLzOut (8400 + 3108 * 3) = true := by
  decide +kernel

theorem foldPair_length : foldPair.length = 3504 := by
  have hlay : (dataSections.map (fun q => (q.1, q.2.length))).take 2 =
      [(RO_FOLD_ODD, 1552), (RO_FOLD_EVEN, 1952)] := by
    rw [dataSections_layout]; rfl
  rw [List.length_flatMap]
  have h2 : (dataSections.take 2).map (fun a => a.2.length) = [1552, 1952] := by
    have h1 : (dataSections.take 2).map (fun q => (q.1, q.2.length)) =
        [(RO_FOLD_ODD, 1552), (RO_FOLD_EVEN, 1952)] := by
      rw [← List.map_take] at hlay; exact hlay
    simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) h1
  rw [h2]; decide

theorem verifyData_split : verifyData = foldPair ++ (BootDp.sgDpConcat ++ tailSecs) := by
  have hmid : ((dataSections.drop 2).take 4).flatMap Prod.snd = BootDp.sgDpConcat := by
    simp only [dataSections, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
      List.take_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, BootDp.sgDpConcat]
  have hds_split : dataSections =
      dataSections.take 2 ++ (dataSections.drop 2).take 4 ++ dataSections.drop 6 := by
    calc dataSections
        = dataSections.take 2 ++ dataSections.drop 2 := (List.take_append_drop 2 dataSections).symm
      _ = dataSections.take 2 ++ ((dataSections.drop 2).take 4 ++ (dataSections.drop 2).drop 4) := by
            rw [List.take_append_drop 4 (dataSections.drop 2)]
      _ = dataSections.take 2 ++ (dataSections.drop 2).take 4 ++ dataSections.drop 6 := by
            rw [← List.append_assoc, List.drop_drop]
  unfold verifyData
  conv_lhs => rw [hds_split, List.flatMap_append, List.flatMap_append, hmid, List.append_assoc]

theorem tailSecs_length : tailSecs.length = 12432 := by
  have h := congrArg List.length verifyData_split
  rw [verifyData_length, List.length_append, List.length_append, foldPair_length,
    BootDp.sgDpConcat_length] at h
  omega

theorem fold_ok : Lz.bytesMatch foldPair Lz.sgLzOut 4896 = true :=
  Lz.bytesMatch_pieces _ 438 8 _ _ (by rw [foldPair_length]) (fun j hj => by
    interval_cases j
    · exact fold_ok0
    · exact fold_ok1
    · exact fold_ok2
    · exact fold_ok3
    · exact fold_ok4
    · exact fold_ok5
    · exact fold_ok6
    · exact fold_ok7)

theorem tail_ok : Lz.bytesMatch tailSecs Lz.sgLzOut 8400 = true :=
  Lz.bytesMatch_pieces _ 3108 4 _ _ (by rw [tailSecs_length]) (fun j hj => by
    interval_cases j
    · exact tail_ok0
    · exact tail_ok1
    · exact tail_ok2
    · exact tail_ok3)

/-- The mid and tail sections of the signer's old data segment, as a list of tables. -/
theorem sgMidTail_eq :
    BootDp.sgMidTailData (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (Lower.books ++ fTables)) ++
      (offerBytes ++ verifyData)) =
    (Lower.books ++ (fTables ++ (offerBytes ++ foldPair))) ++ tailSecs := by
  have hX : (Ntt.data ++ List.replicate 8 (0 : Byte)).length = 109408 := by
    rw [List.length_append, List.length_replicate, Ntt.data_length]
  have hA : (Lower.books ++ (fTables ++ (offerBytes ++ foldPair))).length = 8400 := by
    rw [List.length_append, List.length_append, List.length_append, Lower.books_length,
      fTables_length, foldPair_length, show offerBytes.length = 32 from rfl]
  have hre : ((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (Lower.books ++ fTables)) ++
      (offerBytes ++ verifyData) =
      (Ntt.data ++ List.replicate 8 (0 : Byte)) ++
        ((Lower.books ++ (fTables ++ (offerBytes ++ foldPair))) ++ (BootDp.sgDpConcat ++ tailSecs)) := by
    rw [verifyData_split]; simp only [List.append_assoc]
  rw [hre]
  unfold BootDp.sgMidTailData
  rw [List.drop_left' hX, List.take_left' hA, ← List.append_assoc (Ntt.data ++ List.replicate 8 (0 : Byte)),
    ← List.append_assoc _ BootDp.sgDpConcat,
    List.drop_left' (by rw [List.length_append, List.length_append, hX, hA, BootDp.sgDpConcat_length])]

/-- The unpacked region of the signer holds the mid and tail sections of its old data segment. -/
theorem sg_data_match :
    Lz.bytesMatch (BootDp.sgMidTailData (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++
      (Lower.books ++ fTables)) ++ (offerBytes ++ verifyData))) Lz.sgLzOut 0 = true := by
  rw [sgMidTail_eq, Lz.bytesMatch_append, Lz.bytesMatch_append, Lz.bytesMatch_append,
    Lz.bytesMatch_append, List.length_append, List.length_append, List.length_append,
    Lower.books_length, fTables_length, foldPair_length, show offerBytes.length = 32 from rfl]
  simp only [Bool.and_eq_true]
  exact ⟨⟨books_ok, fTables_ok, offer_ok, fold_ok⟩, tail_ok⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.LzSgTab
