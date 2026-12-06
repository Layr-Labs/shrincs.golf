import ShrincsGolfCandidate.Caps2833.WotsRank.Memory.Pages

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
abbrev NatSpan (P : Nat → Prop) (start n : Nat) := ∀ j : Fin n, P (start+j.val)

theorem natSpan_join {P : Nat → Prop} {start a b : Nat}
    (left : NatSpan P start a) (right : NatSpan P (start+a) b) :
    NatSpan P start (a+b) := by
  intro i
  by_cases h : i.val<a
  · exact left ⟨i.val,h⟩
  · have hh:=i.isLt
    have q:=right ⟨i.val-a,by omega⟩
    change P (start+a+(i.val-a)) at q
    rwa [show start+a+(i.val-a)=start+i.val by omega] at q

theorem natSpan_zero {P : Nat → Prop} {n : Nat} (h : NatSpan P 0 n) :
    ∀ i : Fin n, P i.val := by
  intro i; simpa only [Nat.zero_add] using h i

def commonChunk (i : Nat) : Prop := signChunk i = verifyChunk i
instance (i : Nat) : Decidable (commonChunk i) := inferInstanceAs (Decidable (_ = _))
private theorem common_0_12 : NatSpan (commonChunk) 0 12 := by decide +kernel
private theorem common_12_13 : NatSpan (commonChunk) 12 13 := by decide +kernel
private theorem common_0_25 : NatSpan (commonChunk) 0 25 := @natSpan_join (commonChunk) 0 12 13 common_0_12 common_12_13
private theorem common_25_13 : NatSpan (commonChunk) 25 13 := by decide +kernel
private theorem common_38_13 : NatSpan (commonChunk) 38 13 := by decide +kernel
private theorem common_25_26 : NatSpan (commonChunk) 25 26 := @natSpan_join (commonChunk) 25 13 13 common_25_13 common_38_13
private theorem common_0_51 : NatSpan (commonChunk) 0 51 := @natSpan_join (commonChunk) 0 25 26 common_0_25 common_25_26
private theorem common_51_13 : NatSpan (commonChunk) 51 13 := by decide +kernel
private theorem common_64_13 : NatSpan (commonChunk) 64 13 := by decide +kernel
private theorem common_51_26 : NatSpan (commonChunk) 51 26 := @natSpan_join (commonChunk) 51 13 13 common_51_13 common_64_13
private theorem common_77_13 : NatSpan (commonChunk) 77 13 := by decide +kernel
private theorem common_90_13 : NatSpan (commonChunk) 90 13 := by decide +kernel
private theorem common_77_26 : NatSpan (commonChunk) 77 26 := @natSpan_join (commonChunk) 77 13 13 common_77_13 common_90_13
private theorem common_51_52 : NatSpan (commonChunk) 51 52 := @natSpan_join (commonChunk) 51 26 26 common_51_26 common_77_26
private theorem common_0_103 : NatSpan (commonChunk) 0 103 := @natSpan_join (commonChunk) 0 51 52 common_0_51 common_51_52
private theorem common_103_13 : NatSpan (commonChunk) 103 13 := by decide +kernel
private theorem common_116_13 : NatSpan (commonChunk) 116 13 := by decide +kernel
private theorem common_103_26 : NatSpan (commonChunk) 103 26 := @natSpan_join (commonChunk) 103 13 13 common_103_13 common_116_13
private theorem common_129_13 : NatSpan (commonChunk) 129 13 := by decide +kernel
private theorem common_142_13 : NatSpan (commonChunk) 142 13 := by decide +kernel
private theorem common_129_26 : NatSpan (commonChunk) 129 26 := @natSpan_join (commonChunk) 129 13 13 common_129_13 common_142_13
private theorem common_103_52 : NatSpan (commonChunk) 103 52 := @natSpan_join (commonChunk) 103 26 26 common_103_26 common_129_26
private theorem common_155_13 : NatSpan (commonChunk) 155 13 := by decide +kernel
private theorem common_168_13 : NatSpan (commonChunk) 168 13 := by decide +kernel
private theorem common_155_26 : NatSpan (commonChunk) 155 26 := @natSpan_join (commonChunk) 155 13 13 common_155_13 common_168_13
private theorem common_181_13 : NatSpan (commonChunk) 181 13 := by decide +kernel
private theorem common_194_13 : NatSpan (commonChunk) 194 13 := by decide +kernel
private theorem common_181_26 : NatSpan (commonChunk) 181 26 := @natSpan_join (commonChunk) 181 13 13 common_181_13 common_194_13
private theorem common_155_52 : NatSpan (commonChunk) 155 52 := @natSpan_join (commonChunk) 155 26 26 common_155_26 common_181_26
private theorem common_103_104 : NatSpan (commonChunk) 103 104 := @natSpan_join (commonChunk) 103 52 52 common_103_52 common_155_52
private theorem common_0_207 : NatSpan (commonChunk) 0 207 := @natSpan_join (commonChunk) 0 103 104 common_0_103 common_103_104
private theorem common_207_12 : NatSpan (commonChunk) 207 12 := by decide +kernel
private theorem common_219_13 : NatSpan (commonChunk) 219 13 := by decide +kernel
private theorem common_207_25 : NatSpan (commonChunk) 207 25 := @natSpan_join (commonChunk) 207 12 13 common_207_12 common_219_13
private theorem common_232_13 : NatSpan (commonChunk) 232 13 := by decide +kernel
private theorem common_245_13 : NatSpan (commonChunk) 245 13 := by decide +kernel
private theorem common_232_26 : NatSpan (commonChunk) 232 26 := @natSpan_join (commonChunk) 232 13 13 common_232_13 common_245_13
private theorem common_207_51 : NatSpan (commonChunk) 207 51 := @natSpan_join (commonChunk) 207 25 26 common_207_25 common_232_26
private theorem common_258_13 : NatSpan (commonChunk) 258 13 := by decide +kernel
private theorem common_271_13 : NatSpan (commonChunk) 271 13 := by decide +kernel
private theorem common_258_26 : NatSpan (commonChunk) 258 26 := @natSpan_join (commonChunk) 258 13 13 common_258_13 common_271_13
private theorem common_284_13 : NatSpan (commonChunk) 284 13 := by decide +kernel
private theorem common_297_13 : NatSpan (commonChunk) 297 13 := by decide +kernel
private theorem common_284_26 : NatSpan (commonChunk) 284 26 := @natSpan_join (commonChunk) 284 13 13 common_284_13 common_297_13
private theorem common_258_52 : NatSpan (commonChunk) 258 52 := @natSpan_join (commonChunk) 258 26 26 common_258_26 common_284_26
private theorem common_207_103 : NatSpan (commonChunk) 207 103 := @natSpan_join (commonChunk) 207 51 52 common_207_51 common_258_52
private theorem common_310_13 : NatSpan (commonChunk) 310 13 := by decide +kernel
private theorem common_323_13 : NatSpan (commonChunk) 323 13 := by decide +kernel
private theorem common_310_26 : NatSpan (commonChunk) 310 26 := @natSpan_join (commonChunk) 310 13 13 common_310_13 common_323_13
private theorem common_336_13 : NatSpan (commonChunk) 336 13 := by decide +kernel
private theorem common_349_13 : NatSpan (commonChunk) 349 13 := by decide +kernel
private theorem common_336_26 : NatSpan (commonChunk) 336 26 := @natSpan_join (commonChunk) 336 13 13 common_336_13 common_349_13
private theorem common_310_52 : NatSpan (commonChunk) 310 52 := @natSpan_join (commonChunk) 310 26 26 common_310_26 common_336_26
private theorem common_362_13 : NatSpan (commonChunk) 362 13 := by decide +kernel
private theorem common_375_13 : NatSpan (commonChunk) 375 13 := by decide +kernel
private theorem common_362_26 : NatSpan (commonChunk) 362 26 := @natSpan_join (commonChunk) 362 13 13 common_362_13 common_375_13
private theorem common_388_13 : NatSpan (commonChunk) 388 13 := by decide +kernel
private theorem common_401_13 : NatSpan (commonChunk) 401 13 := by decide +kernel
private theorem common_388_26 : NatSpan (commonChunk) 388 26 := @natSpan_join (commonChunk) 388 13 13 common_388_13 common_401_13
private theorem common_362_52 : NatSpan (commonChunk) 362 52 := @natSpan_join (commonChunk) 362 26 26 common_362_26 common_388_26
private theorem common_310_104 : NatSpan (commonChunk) 310 104 := @natSpan_join (commonChunk) 310 52 52 common_310_52 common_362_52
private theorem common_207_207 : NatSpan (commonChunk) 207 207 := @natSpan_join (commonChunk) 207 103 104 common_207_103 common_310_104
private theorem common_0_414 : NatSpan (commonChunk) 0 414 := @natSpan_join (commonChunk) 0 207 207 common_0_207 common_207_207
private theorem common_414_12 : NatSpan (commonChunk) 414 12 := by decide +kernel
private theorem common_426_13 : NatSpan (commonChunk) 426 13 := by decide +kernel
private theorem common_414_25 : NatSpan (commonChunk) 414 25 := @natSpan_join (commonChunk) 414 12 13 common_414_12 common_426_13
private theorem common_439_13 : NatSpan (commonChunk) 439 13 := by decide +kernel
private theorem common_452_13 : NatSpan (commonChunk) 452 13 := by decide +kernel
private theorem common_439_26 : NatSpan (commonChunk) 439 26 := @natSpan_join (commonChunk) 439 13 13 common_439_13 common_452_13
private theorem common_414_51 : NatSpan (commonChunk) 414 51 := @natSpan_join (commonChunk) 414 25 26 common_414_25 common_439_26
private theorem common_465_13 : NatSpan (commonChunk) 465 13 := by decide +kernel
private theorem common_478_13 : NatSpan (commonChunk) 478 13 := by decide +kernel
private theorem common_465_26 : NatSpan (commonChunk) 465 26 := @natSpan_join (commonChunk) 465 13 13 common_465_13 common_478_13
private theorem common_491_13 : NatSpan (commonChunk) 491 13 := by decide +kernel
private theorem common_504_13 : NatSpan (commonChunk) 504 13 := by decide +kernel
private theorem common_491_26 : NatSpan (commonChunk) 491 26 := @natSpan_join (commonChunk) 491 13 13 common_491_13 common_504_13
private theorem common_465_52 : NatSpan (commonChunk) 465 52 := @natSpan_join (commonChunk) 465 26 26 common_465_26 common_491_26
private theorem common_414_103 : NatSpan (commonChunk) 414 103 := @natSpan_join (commonChunk) 414 51 52 common_414_51 common_465_52
private theorem common_517_13 : NatSpan (commonChunk) 517 13 := by decide +kernel
private theorem common_530_13 : NatSpan (commonChunk) 530 13 := by decide +kernel
private theorem common_517_26 : NatSpan (commonChunk) 517 26 := @natSpan_join (commonChunk) 517 13 13 common_517_13 common_530_13
private theorem common_543_13 : NatSpan (commonChunk) 543 13 := by decide +kernel
private theorem common_556_13 : NatSpan (commonChunk) 556 13 := by decide +kernel
private theorem common_543_26 : NatSpan (commonChunk) 543 26 := @natSpan_join (commonChunk) 543 13 13 common_543_13 common_556_13
private theorem common_517_52 : NatSpan (commonChunk) 517 52 := @natSpan_join (commonChunk) 517 26 26 common_517_26 common_543_26
private theorem common_569_13 : NatSpan (commonChunk) 569 13 := by decide +kernel
private theorem common_582_13 : NatSpan (commonChunk) 582 13 := by decide +kernel
private theorem common_569_26 : NatSpan (commonChunk) 569 26 := @natSpan_join (commonChunk) 569 13 13 common_569_13 common_582_13
private theorem common_595_13 : NatSpan (commonChunk) 595 13 := by decide +kernel
private theorem common_608_13 : NatSpan (commonChunk) 608 13 := by decide +kernel
private theorem common_595_26 : NatSpan (commonChunk) 595 26 := @natSpan_join (commonChunk) 595 13 13 common_595_13 common_608_13
private theorem common_569_52 : NatSpan (commonChunk) 569 52 := @natSpan_join (commonChunk) 569 26 26 common_569_26 common_595_26
private theorem common_517_104 : NatSpan (commonChunk) 517 104 := @natSpan_join (commonChunk) 517 52 52 common_517_52 common_569_52
private theorem common_414_207 : NatSpan (commonChunk) 414 207 := @natSpan_join (commonChunk) 414 103 104 common_414_103 common_517_104
private theorem common_621_13 : NatSpan (commonChunk) 621 13 := by decide +kernel
private theorem common_634_13 : NatSpan (commonChunk) 634 13 := by decide +kernel
private theorem common_621_26 : NatSpan (commonChunk) 621 26 := @natSpan_join (commonChunk) 621 13 13 common_621_13 common_634_13
private theorem common_647_13 : NatSpan (commonChunk) 647 13 := by decide +kernel
private theorem common_660_13 : NatSpan (commonChunk) 660 13 := by decide +kernel
private theorem common_647_26 : NatSpan (commonChunk) 647 26 := @natSpan_join (commonChunk) 647 13 13 common_647_13 common_660_13
private theorem common_621_52 : NatSpan (commonChunk) 621 52 := @natSpan_join (commonChunk) 621 26 26 common_621_26 common_647_26
private theorem common_673_13 : NatSpan (commonChunk) 673 13 := by decide +kernel
private theorem common_686_13 : NatSpan (commonChunk) 686 13 := by decide +kernel
private theorem common_673_26 : NatSpan (commonChunk) 673 26 := @natSpan_join (commonChunk) 673 13 13 common_673_13 common_686_13
private theorem common_699_13 : NatSpan (commonChunk) 699 13 := by decide +kernel
private theorem common_712_13 : NatSpan (commonChunk) 712 13 := by decide +kernel
private theorem common_699_26 : NatSpan (commonChunk) 699 26 := @natSpan_join (commonChunk) 699 13 13 common_699_13 common_712_13
private theorem common_673_52 : NatSpan (commonChunk) 673 52 := @natSpan_join (commonChunk) 673 26 26 common_673_26 common_699_26
private theorem common_621_104 : NatSpan (commonChunk) 621 104 := @natSpan_join (commonChunk) 621 52 52 common_621_52 common_673_52
private theorem common_725_13 : NatSpan (commonChunk) 725 13 := by decide +kernel
private theorem common_738_13 : NatSpan (commonChunk) 738 13 := by decide +kernel
private theorem common_725_26 : NatSpan (commonChunk) 725 26 := @natSpan_join (commonChunk) 725 13 13 common_725_13 common_738_13
private theorem common_751_13 : NatSpan (commonChunk) 751 13 := by decide +kernel
private theorem common_764_13 : NatSpan (commonChunk) 764 13 := by decide +kernel
private theorem common_751_26 : NatSpan (commonChunk) 751 26 := @natSpan_join (commonChunk) 751 13 13 common_751_13 common_764_13
private theorem common_725_52 : NatSpan (commonChunk) 725 52 := @natSpan_join (commonChunk) 725 26 26 common_725_26 common_751_26
private theorem common_777_13 : NatSpan (commonChunk) 777 13 := by decide +kernel
private theorem common_790_13 : NatSpan (commonChunk) 790 13 := by decide +kernel
private theorem common_777_26 : NatSpan (commonChunk) 777 26 := @natSpan_join (commonChunk) 777 13 13 common_777_13 common_790_13
private theorem common_803_13 : NatSpan (commonChunk) 803 13 := by decide +kernel
private theorem common_816_13 : NatSpan (commonChunk) 816 13 := by decide +kernel
private theorem common_803_26 : NatSpan (commonChunk) 803 26 := @natSpan_join (commonChunk) 803 13 13 common_803_13 common_816_13
private theorem common_777_52 : NatSpan (commonChunk) 777 52 := @natSpan_join (commonChunk) 777 26 26 common_777_26 common_803_26
private theorem common_725_104 : NatSpan (commonChunk) 725 104 := @natSpan_join (commonChunk) 725 52 52 common_725_52 common_777_52
private theorem common_621_208 : NatSpan (commonChunk) 621 208 := @natSpan_join (commonChunk) 621 104 104 common_621_104 common_725_104
private theorem common_414_415 : NatSpan (commonChunk) 414 415 := @natSpan_join (commonChunk) 414 207 208 common_414_207 common_621_208
private theorem common_0_829 : NatSpan (commonChunk) 0 829 := @natSpan_join (commonChunk) 0 414 415 common_0_414 common_414_415
private theorem common_829_12 : NatSpan (commonChunk) 829 12 := by decide +kernel
private theorem common_841_13 : NatSpan (commonChunk) 841 13 := by decide +kernel
private theorem common_829_25 : NatSpan (commonChunk) 829 25 := @natSpan_join (commonChunk) 829 12 13 common_829_12 common_841_13
private theorem common_854_13 : NatSpan (commonChunk) 854 13 := by decide +kernel
private theorem common_867_13 : NatSpan (commonChunk) 867 13 := by decide +kernel
private theorem common_854_26 : NatSpan (commonChunk) 854 26 := @natSpan_join (commonChunk) 854 13 13 common_854_13 common_867_13
private theorem common_829_51 : NatSpan (commonChunk) 829 51 := @natSpan_join (commonChunk) 829 25 26 common_829_25 common_854_26
private theorem common_880_13 : NatSpan (commonChunk) 880 13 := by decide +kernel
private theorem common_893_13 : NatSpan (commonChunk) 893 13 := by decide +kernel
private theorem common_880_26 : NatSpan (commonChunk) 880 26 := @natSpan_join (commonChunk) 880 13 13 common_880_13 common_893_13
private theorem common_906_13 : NatSpan (commonChunk) 906 13 := by decide +kernel
private theorem common_919_13 : NatSpan (commonChunk) 919 13 := by decide +kernel
private theorem common_906_26 : NatSpan (commonChunk) 906 26 := @natSpan_join (commonChunk) 906 13 13 common_906_13 common_919_13
private theorem common_880_52 : NatSpan (commonChunk) 880 52 := @natSpan_join (commonChunk) 880 26 26 common_880_26 common_906_26
private theorem common_829_103 : NatSpan (commonChunk) 829 103 := @natSpan_join (commonChunk) 829 51 52 common_829_51 common_880_52
private theorem common_932_13 : NatSpan (commonChunk) 932 13 := by decide +kernel
private theorem common_945_13 : NatSpan (commonChunk) 945 13 := by decide +kernel
private theorem common_932_26 : NatSpan (commonChunk) 932 26 := @natSpan_join (commonChunk) 932 13 13 common_932_13 common_945_13
private theorem common_958_13 : NatSpan (commonChunk) 958 13 := by decide +kernel
private theorem common_971_13 : NatSpan (commonChunk) 971 13 := by decide +kernel
private theorem common_958_26 : NatSpan (commonChunk) 958 26 := @natSpan_join (commonChunk) 958 13 13 common_958_13 common_971_13
private theorem common_932_52 : NatSpan (commonChunk) 932 52 := @natSpan_join (commonChunk) 932 26 26 common_932_26 common_958_26
private theorem common_984_13 : NatSpan (commonChunk) 984 13 := by decide +kernel
private theorem common_997_13 : NatSpan (commonChunk) 997 13 := by decide +kernel
private theorem common_984_26 : NatSpan (commonChunk) 984 26 := @natSpan_join (commonChunk) 984 13 13 common_984_13 common_997_13
private theorem common_1010_13 : NatSpan (commonChunk) 1010 13 := by decide +kernel
private theorem common_1023_13 : NatSpan (commonChunk) 1023 13 := by decide +kernel
private theorem common_1010_26 : NatSpan (commonChunk) 1010 26 := @natSpan_join (commonChunk) 1010 13 13 common_1010_13 common_1023_13
private theorem common_984_52 : NatSpan (commonChunk) 984 52 := @natSpan_join (commonChunk) 984 26 26 common_984_26 common_1010_26
private theorem common_932_104 : NatSpan (commonChunk) 932 104 := @natSpan_join (commonChunk) 932 52 52 common_932_52 common_984_52
private theorem common_829_207 : NatSpan (commonChunk) 829 207 := @natSpan_join (commonChunk) 829 103 104 common_829_103 common_932_104
private theorem common_1036_13 : NatSpan (commonChunk) 1036 13 := by decide +kernel
private theorem common_1049_13 : NatSpan (commonChunk) 1049 13 := by decide +kernel
private theorem common_1036_26 : NatSpan (commonChunk) 1036 26 := @natSpan_join (commonChunk) 1036 13 13 common_1036_13 common_1049_13
private theorem common_1062_13 : NatSpan (commonChunk) 1062 13 := by decide +kernel
private theorem common_1075_13 : NatSpan (commonChunk) 1075 13 := by decide +kernel
private theorem common_1062_26 : NatSpan (commonChunk) 1062 26 := @natSpan_join (commonChunk) 1062 13 13 common_1062_13 common_1075_13
private theorem common_1036_52 : NatSpan (commonChunk) 1036 52 := @natSpan_join (commonChunk) 1036 26 26 common_1036_26 common_1062_26
private theorem common_1088_13 : NatSpan (commonChunk) 1088 13 := by decide +kernel
private theorem common_1101_13 : NatSpan (commonChunk) 1101 13 := by decide +kernel
private theorem common_1088_26 : NatSpan (commonChunk) 1088 26 := @natSpan_join (commonChunk) 1088 13 13 common_1088_13 common_1101_13
private theorem common_1114_13 : NatSpan (commonChunk) 1114 13 := by decide +kernel
private theorem common_1127_13 : NatSpan (commonChunk) 1127 13 := by decide +kernel
private theorem common_1114_26 : NatSpan (commonChunk) 1114 26 := @natSpan_join (commonChunk) 1114 13 13 common_1114_13 common_1127_13
private theorem common_1088_52 : NatSpan (commonChunk) 1088 52 := @natSpan_join (commonChunk) 1088 26 26 common_1088_26 common_1114_26
private theorem common_1036_104 : NatSpan (commonChunk) 1036 104 := @natSpan_join (commonChunk) 1036 52 52 common_1036_52 common_1088_52
private theorem common_1140_13 : NatSpan (commonChunk) 1140 13 := by decide +kernel
private theorem common_1153_13 : NatSpan (commonChunk) 1153 13 := by decide +kernel
private theorem common_1140_26 : NatSpan (commonChunk) 1140 26 := @natSpan_join (commonChunk) 1140 13 13 common_1140_13 common_1153_13
private theorem common_1166_13 : NatSpan (commonChunk) 1166 13 := by decide +kernel
private theorem common_1179_13 : NatSpan (commonChunk) 1179 13 := by decide +kernel
private theorem common_1166_26 : NatSpan (commonChunk) 1166 26 := @natSpan_join (commonChunk) 1166 13 13 common_1166_13 common_1179_13
private theorem common_1140_52 : NatSpan (commonChunk) 1140 52 := @natSpan_join (commonChunk) 1140 26 26 common_1140_26 common_1166_26
private theorem common_1192_13 : NatSpan (commonChunk) 1192 13 := by decide +kernel
private theorem common_1205_13 : NatSpan (commonChunk) 1205 13 := by decide +kernel
private theorem common_1192_26 : NatSpan (commonChunk) 1192 26 := @natSpan_join (commonChunk) 1192 13 13 common_1192_13 common_1205_13
private theorem common_1218_13 : NatSpan (commonChunk) 1218 13 := by decide +kernel
private theorem common_1231_13 : NatSpan (commonChunk) 1231 13 := by decide +kernel
private theorem common_1218_26 : NatSpan (commonChunk) 1218 26 := @natSpan_join (commonChunk) 1218 13 13 common_1218_13 common_1231_13
private theorem common_1192_52 : NatSpan (commonChunk) 1192 52 := @natSpan_join (commonChunk) 1192 26 26 common_1192_26 common_1218_26
private theorem common_1140_104 : NatSpan (commonChunk) 1140 104 := @natSpan_join (commonChunk) 1140 52 52 common_1140_52 common_1192_52
private theorem common_1036_208 : NatSpan (commonChunk) 1036 208 := @natSpan_join (commonChunk) 1036 104 104 common_1036_104 common_1140_104
private theorem common_829_415 : NatSpan (commonChunk) 829 415 := @natSpan_join (commonChunk) 829 207 208 common_829_207 common_1036_208
private theorem common_1244_12 : NatSpan (commonChunk) 1244 12 := by decide +kernel
private theorem common_1256_13 : NatSpan (commonChunk) 1256 13 := by decide +kernel
private theorem common_1244_25 : NatSpan (commonChunk) 1244 25 := @natSpan_join (commonChunk) 1244 12 13 common_1244_12 common_1256_13
private theorem common_1269_13 : NatSpan (commonChunk) 1269 13 := by decide +kernel
private theorem common_1282_13 : NatSpan (commonChunk) 1282 13 := by decide +kernel
private theorem common_1269_26 : NatSpan (commonChunk) 1269 26 := @natSpan_join (commonChunk) 1269 13 13 common_1269_13 common_1282_13
private theorem common_1244_51 : NatSpan (commonChunk) 1244 51 := @natSpan_join (commonChunk) 1244 25 26 common_1244_25 common_1269_26
private theorem common_1295_13 : NatSpan (commonChunk) 1295 13 := by decide +kernel
private theorem common_1308_13 : NatSpan (commonChunk) 1308 13 := by decide +kernel
private theorem common_1295_26 : NatSpan (commonChunk) 1295 26 := @natSpan_join (commonChunk) 1295 13 13 common_1295_13 common_1308_13
private theorem common_1321_13 : NatSpan (commonChunk) 1321 13 := by decide +kernel
private theorem common_1334_13 : NatSpan (commonChunk) 1334 13 := by decide +kernel
private theorem common_1321_26 : NatSpan (commonChunk) 1321 26 := @natSpan_join (commonChunk) 1321 13 13 common_1321_13 common_1334_13
private theorem common_1295_52 : NatSpan (commonChunk) 1295 52 := @natSpan_join (commonChunk) 1295 26 26 common_1295_26 common_1321_26
private theorem common_1244_103 : NatSpan (commonChunk) 1244 103 := @natSpan_join (commonChunk) 1244 51 52 common_1244_51 common_1295_52
private theorem common_1347_13 : NatSpan (commonChunk) 1347 13 := by decide +kernel
private theorem common_1360_13 : NatSpan (commonChunk) 1360 13 := by decide +kernel
private theorem common_1347_26 : NatSpan (commonChunk) 1347 26 := @natSpan_join (commonChunk) 1347 13 13 common_1347_13 common_1360_13
private theorem common_1373_13 : NatSpan (commonChunk) 1373 13 := by decide +kernel
private theorem common_1386_13 : NatSpan (commonChunk) 1386 13 := by decide +kernel
private theorem common_1373_26 : NatSpan (commonChunk) 1373 26 := @natSpan_join (commonChunk) 1373 13 13 common_1373_13 common_1386_13
private theorem common_1347_52 : NatSpan (commonChunk) 1347 52 := @natSpan_join (commonChunk) 1347 26 26 common_1347_26 common_1373_26
private theorem common_1399_13 : NatSpan (commonChunk) 1399 13 := by decide +kernel
private theorem common_1412_13 : NatSpan (commonChunk) 1412 13 := by decide +kernel
private theorem common_1399_26 : NatSpan (commonChunk) 1399 26 := @natSpan_join (commonChunk) 1399 13 13 common_1399_13 common_1412_13
private theorem common_1425_13 : NatSpan (commonChunk) 1425 13 := by decide +kernel
private theorem common_1438_13 : NatSpan (commonChunk) 1438 13 := by decide +kernel
private theorem common_1425_26 : NatSpan (commonChunk) 1425 26 := @natSpan_join (commonChunk) 1425 13 13 common_1425_13 common_1438_13
private theorem common_1399_52 : NatSpan (commonChunk) 1399 52 := @natSpan_join (commonChunk) 1399 26 26 common_1399_26 common_1425_26
private theorem common_1347_104 : NatSpan (commonChunk) 1347 104 := @natSpan_join (commonChunk) 1347 52 52 common_1347_52 common_1399_52
private theorem common_1244_207 : NatSpan (commonChunk) 1244 207 := @natSpan_join (commonChunk) 1244 103 104 common_1244_103 common_1347_104
private theorem common_1451_13 : NatSpan (commonChunk) 1451 13 := by decide +kernel
private theorem common_1464_13 : NatSpan (commonChunk) 1464 13 := by decide +kernel
private theorem common_1451_26 : NatSpan (commonChunk) 1451 26 := @natSpan_join (commonChunk) 1451 13 13 common_1451_13 common_1464_13
private theorem common_1477_13 : NatSpan (commonChunk) 1477 13 := by decide +kernel
private theorem common_1490_13 : NatSpan (commonChunk) 1490 13 := by decide +kernel
private theorem common_1477_26 : NatSpan (commonChunk) 1477 26 := @natSpan_join (commonChunk) 1477 13 13 common_1477_13 common_1490_13
private theorem common_1451_52 : NatSpan (commonChunk) 1451 52 := @natSpan_join (commonChunk) 1451 26 26 common_1451_26 common_1477_26
private theorem common_1503_13 : NatSpan (commonChunk) 1503 13 := by decide +kernel
private theorem common_1516_13 : NatSpan (commonChunk) 1516 13 := by decide +kernel
private theorem common_1503_26 : NatSpan (commonChunk) 1503 26 := @natSpan_join (commonChunk) 1503 13 13 common_1503_13 common_1516_13
private theorem common_1529_13 : NatSpan (commonChunk) 1529 13 := by decide +kernel
private theorem common_1542_13 : NatSpan (commonChunk) 1542 13 := by decide +kernel
private theorem common_1529_26 : NatSpan (commonChunk) 1529 26 := @natSpan_join (commonChunk) 1529 13 13 common_1529_13 common_1542_13
private theorem common_1503_52 : NatSpan (commonChunk) 1503 52 := @natSpan_join (commonChunk) 1503 26 26 common_1503_26 common_1529_26
private theorem common_1451_104 : NatSpan (commonChunk) 1451 104 := @natSpan_join (commonChunk) 1451 52 52 common_1451_52 common_1503_52
private theorem common_1555_13 : NatSpan (commonChunk) 1555 13 := by decide +kernel
private theorem common_1568_13 : NatSpan (commonChunk) 1568 13 := by decide +kernel
private theorem common_1555_26 : NatSpan (commonChunk) 1555 26 := @natSpan_join (commonChunk) 1555 13 13 common_1555_13 common_1568_13
private theorem common_1581_13 : NatSpan (commonChunk) 1581 13 := by decide +kernel
private theorem common_1594_13 : NatSpan (commonChunk) 1594 13 := by decide +kernel
private theorem common_1581_26 : NatSpan (commonChunk) 1581 26 := @natSpan_join (commonChunk) 1581 13 13 common_1581_13 common_1594_13
private theorem common_1555_52 : NatSpan (commonChunk) 1555 52 := @natSpan_join (commonChunk) 1555 26 26 common_1555_26 common_1581_26
private theorem common_1607_13 : NatSpan (commonChunk) 1607 13 := by decide +kernel
private theorem common_1620_13 : NatSpan (commonChunk) 1620 13 := by decide +kernel
private theorem common_1607_26 : NatSpan (commonChunk) 1607 26 := @natSpan_join (commonChunk) 1607 13 13 common_1607_13 common_1620_13
private theorem common_1633_13 : NatSpan (commonChunk) 1633 13 := by decide +kernel
private theorem common_1646_13 : NatSpan (commonChunk) 1646 13 := by decide +kernel
private theorem common_1633_26 : NatSpan (commonChunk) 1633 26 := @natSpan_join (commonChunk) 1633 13 13 common_1633_13 common_1646_13
private theorem common_1607_52 : NatSpan (commonChunk) 1607 52 := @natSpan_join (commonChunk) 1607 26 26 common_1607_26 common_1633_26
private theorem common_1555_104 : NatSpan (commonChunk) 1555 104 := @natSpan_join (commonChunk) 1555 52 52 common_1555_52 common_1607_52
private theorem common_1451_208 : NatSpan (commonChunk) 1451 208 := @natSpan_join (commonChunk) 1451 104 104 common_1451_104 common_1555_104
private theorem common_1244_415 : NatSpan (commonChunk) 1244 415 := @natSpan_join (commonChunk) 1244 207 208 common_1244_207 common_1451_208
private theorem common_829_830 : NatSpan (commonChunk) 829 830 := @natSpan_join (commonChunk) 829 415 415 common_829_415 common_1244_415
private theorem common_0_1659 : NatSpan (commonChunk) 0 1659 := @natSpan_join (commonChunk) 0 829 830 common_0_829 common_829_830
theorem cdfChunks : ∀ i : Fin 1659, commonChunk i.val := natSpan_zero common_0_1659
private theorem last_words : ∀ i : Fin 21,
    read32 signChunk (424704+4*i.val) = read32 verifyChunk (424704+4*i.val) := by decide +kernel

theorem common_read32 (off : Nat) (small : off+4≤424788) (aligned : off%4=0) :
    read32 signChunk off = read32 verifyChunk off := by
  by_cases lo : off<424704
  · have h:=cdfChunks ⟨off/256,by omega⟩
    change signChunk (off/256)=verifyChunk (off/256) at h
    simp only [read32,h]
  · have h:=last_words ⟨(off-424704)/4,by omega⟩
    change read32 signChunk (424704+4*((off-424704)/4))=_ at h
    rwa [show 424704+4*((off-424704)/4)=off by omega] at h

theorem common_value (off n : Nat) (small : off+4*n≤424788) (aligned : off%4=0) :
    readValue signChunk off n=readValue verifyChunk off n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [readValue]
    rw [ih (by omega),common_read32 _ (by omega) (by omega)]
#print axioms common_value
end ShrincsGolfCandidate.Caps2833.WotsRank.Memory
