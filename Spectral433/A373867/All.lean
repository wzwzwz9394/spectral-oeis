import A373867.Combine
import A373867.Bands
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Leyland.Verify
lemma rows35 {y : ℕ} (h : 0 < y) (hy : y ≤ 35) : row y = true := by
  exact band_get through35 (by omega) hy
lemma rows50 {y : ℕ} (h : 0 < y) (hy : y ≤ 50) : row y = true := by
  by_cases he : y ≤ 35
  · exact rows35 h he
  exact band_get through50 (by omega) hy
lemma rows62 {y : ℕ} (h : 0 < y) (hy : y ≤ 62) : row y = true := by
  by_cases he : y ≤ 50
  · exact rows50 h he
  exact band_get through62 (by omega) hy
lemma rows72 {y : ℕ} (h : 0 < y) (hy : y ≤ 72) : row y = true := by
  by_cases he : y ≤ 62
  · exact rows62 h he
  exact band_get through72 (by omega) hy
lemma rows81 {y : ℕ} (h : 0 < y) (hy : y ≤ 81) : row y = true := by
  by_cases he : y ≤ 72
  · exact rows72 h he
  exact band_get through81 (by omega) hy
lemma rows89 {y : ℕ} (h : 0 < y) (hy : y ≤ 89) : row y = true := by
  by_cases he : y ≤ 81
  · exact rows81 h he
  exact band_get through89 (by omega) hy
lemma rows96 {y : ℕ} (h : 0 < y) (hy : y ≤ 96) : row y = true := by
  by_cases he : y ≤ 89
  · exact rows89 h he
  exact band_get through96 (by omega) hy
lemma rows102 {y : ℕ} (h : 0 < y) (hy : y ≤ 102) : row y = true := by
  by_cases he : y ≤ 96
  · exact rows96 h he
  exact band_get through102 (by omega) hy
lemma rows108 {y : ℕ} (h : 0 < y) (hy : y ≤ 108) : row y = true := by
  by_cases he : y ≤ 102
  · exact rows102 h he
  exact band_get through108 (by omega) hy
lemma rows114 {y : ℕ} (h : 0 < y) (hy : y ≤ 114) : row y = true := by
  by_cases he : y ≤ 108
  · exact rows108 h he
  exact band_get through114 (by omega) hy
lemma rows120 {y : ℕ} (h : 0 < y) (hy : y ≤ 120) : row y = true := by
  by_cases he : y ≤ 114
  · exact rows114 h he
  exact band_get through120 (by omega) hy
lemma rows126 {y : ℕ} (h : 0 < y) (hy : y ≤ 126) : row y = true := by
  by_cases he : y ≤ 120
  · exact rows120 h he
  exact band_get through126 (by omega) hy
lemma rows132 {y : ℕ} (h : 0 < y) (hy : y ≤ 132) : row y = true := by
  by_cases he : y ≤ 126
  · exact rows126 h he
  exact band_get through132 (by omega) hy
lemma rows138 {y : ℕ} (h : 0 < y) (hy : y ≤ 138) : row y = true := by
  by_cases he : y ≤ 132
  · exact rows132 h he
  exact band_get through138 (by omega) hy
lemma rows144 {y : ℕ} (h : 0 < y) (hy : y ≤ 144) : row y = true := by
  by_cases he : y ≤ 138
  · exact rows138 h he
  exact band_get through144 (by omega) hy
lemma rows150 {y : ℕ} (h : 0 < y) (hy : y ≤ 150) : row y = true := by
  by_cases he : y ≤ 144
  · exact rows144 h he
  exact band_get through150 (by omega) hy
lemma rows156 {y : ℕ} (h : 0 < y) (hy : y ≤ 156) : row y = true := by
  by_cases he : y ≤ 150
  · exact rows150 h he
  exact band_get through156 (by omega) hy
lemma rows162 {y : ℕ} (h : 0 < y) (hy : y ≤ 162) : row y = true := by
  by_cases he : y ≤ 156
  · exact rows156 h he
  exact band_get through162 (by omega) hy
lemma rows170 {y : ℕ} (h : 0 < y) (hy : y ≤ 170) : row y = true := by
  by_cases he : y ≤ 162
  · exact rows162 h he
  exact band_get through170 (by omega) hy
lemma rows180 {y : ℕ} (h : 0 < y) (hy : y ≤ 180) : row y = true := by
  by_cases he : y ≤ 170
  · exact rows170 h he
  exact band_get through180 (by omega) hy
lemma rows192 {y : ℕ} (h : 0 < y) (hy : y ≤ 192) : row y = true := by
  by_cases he : y ≤ 180
  · exact rows180 h he
  exact band_get through192 (by omega) hy
lemma rows208 {y : ℕ} (h : 0 < y) (hy : y ≤ 208) : row y = true := by
  by_cases he : y ≤ 192
  · exact rows192 h he
  exact band_get through208 (by omega) hy
lemma rows230 {y : ℕ} (h : 0 < y) (hy : y ≤ 230) : row y = true := by
  by_cases he : y ≤ 208
  · exact rows208 h he
  exact band_get through230 (by omega) hy
lemma rows255 {y : ℕ} (h : 0 < y) (hy : y ≤ 255) : row y = true := by
  by_cases he : y ≤ 230
  · exact rows230 h he
  exact band_get through255 (by omega) hy
lemma rows290 {y : ℕ} (h : 0 < y) (hy : y ≤ 290) : row y = true := by
  by_cases he : y ≤ 255
  · exact rows255 h he
  exact band_get through290 (by omega) hy
lemma rows330 {y : ℕ} (h : 0 < y) (hy : y ≤ 330) : row y = true := by
  by_cases he : y ≤ 290
  · exact rows290 h he
  exact band_get through330 (by omega) hy
lemma rows370 {y : ℕ} (h : 0 < y) (hy : y ≤ 370) : row y = true := by
  by_cases he : y ≤ 330
  · exact rows330 h he
  exact band_get through370 (by omega) hy
lemma rows410 {y : ℕ} (h : 0 < y) (hy : y ≤ 410) : row y = true := by
  by_cases he : y ≤ 370
  · exact rows370 h he
  exact band_get through410 (by omega) hy
lemma rows460 {y : ℕ} (h : 0 < y) (hy : y ≤ 460) : row y = true := by
  by_cases he : y ≤ 410
  · exact rows410 h he
  exact band_get through460 (by omega) hy
lemma rows510 {y : ℕ} (h : 0 < y) (hy : y ≤ 510) : row y = true := by
  by_cases he : y ≤ 460
  · exact rows460 h he
  exact band_get through510 (by omega) hy
lemma rows560 {y : ℕ} (h : 0 < y) (hy : y ≤ 560) : row y = true := by
  by_cases he : y ≤ 510
  · exact rows510 h he
  exact band_get through560 (by omega) hy
lemma rows610 {y : ℕ} (h : 0 < y) (hy : y ≤ 610) : row y = true := by
  by_cases he : y ≤ 560
  · exact rows560 h he
  exact band_get through610 (by omega) hy
lemma rows660 {y : ℕ} (h : 0 < y) (hy : y ≤ 660) : row y = true := by
  by_cases he : y ≤ 610
  · exact rows610 h he
  exact band_get through660 (by omega) hy
lemma rows710 {y : ℕ} (h : 0 < y) (hy : y ≤ 710) : row y = true := by
  by_cases he : y ≤ 660
  · exact rows660 h he
  exact band_get through710 (by omega) hy
lemma rows760 {y : ℕ} (h : 0 < y) (hy : y ≤ 760) : row y = true := by
  by_cases he : y ≤ 710
  · exact rows710 h he
  exact band_get through760 (by omega) hy
lemma rows810 {y : ℕ} (h : 0 < y) (hy : y ≤ 810) : row y = true := by
  by_cases he : y ≤ 760
  · exact rows760 h he
  exact band_get through810 (by omega) hy
lemma rows860 {y : ℕ} (h : 0 < y) (hy : y ≤ 860) : row y = true := by
  by_cases he : y ≤ 810
  · exact rows810 h he
  exact band_get through860 (by omega) hy
lemma rows910 {y : ℕ} (h : 0 < y) (hy : y ≤ 910) : row y = true := by
  by_cases he : y ≤ 860
  · exact rows860 h he
  exact band_get through910 (by omega) hy
lemma rows960 {y : ℕ} (h : 0 < y) (hy : y ≤ 960) : row y = true := by
  by_cases he : y ≤ 910
  · exact rows910 h he
  exact band_get through960 (by omega) hy
lemma rows1010 {y : ℕ} (h : 0 < y) (hy : y ≤ 1010) : row y = true := by
  by_cases he : y ≤ 960
  · exact rows960 h he
  exact band_get through1010 (by omega) hy
lemma rows1060 {y : ℕ} (h : 0 < y) (hy : y ≤ 1060) : row y = true := by
  by_cases he : y ≤ 1010
  · exact rows1010 h he
  exact band_get through1060 (by omega) hy
lemma rows1110 {y : ℕ} (h : 0 < y) (hy : y ≤ 1110) : row y = true := by
  by_cases he : y ≤ 1060
  · exact rows1060 h he
  exact band_get through1110 (by omega) hy
lemma rows1151 {y : ℕ} (h : 0 < y) (hy : y ≤ 1151) : row y = true := by
  by_cases he : y ≤ 1110
  · exact rows1110 h he
  exact band_get through1151 (by omega) hy
theorem all_rows (y : ℕ) (h : 0 < y) (hy : y < 1152) : row y = true :=
  rows1151 h (by omega)
end Leyland.Verify
#print axioms Leyland.Verify.all_rows
