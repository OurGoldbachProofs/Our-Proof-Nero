import Q484.MovingCompare.OrbitSmall
import Q484.MovingCompare.OrbitSizeBits
import Q484.MovingCompare.OrbitHeight

namespace Q484.MovingCompare

theorem orbit_choices {u n M P wave : ℕ} {W R precision δ : ℝ}
    (hu : 1 ≤ (u:ℝ)) (hu' : (u:ℝ)+2 ≤ W) (hr : 128*(u:ℝ) ≤ R)
    (hn : n+1 ≤ u) (hm : (M:ℝ) ≤ W) (hp : (P:ℝ) ≤ W)
    (hprec : 0 ≤ precision) (hwave : wave ≤ 2^u)
    (hd : 0 ≤ δ) (he : δ ≤ 1 / (2:ℝ)^(P+u+2)) :
    let T := ⌈W⌉₊+u+1
    let bits := P+u+(2*u+2*M+T+1)+4
    (T:ℝ) ≤ 2*W ∧ (wave:ℝ)*(δ+2^W) ≤ 2^T ∧
    (wave:ℝ)*(δ+(2 / (2:ℝ)^bits)*2^W) ≤ 1 / (2:ℝ)^(P+1) ∧
    W ≤ W*R ∧
    ((u+u*(n+1)+(bits+2)*2+(bits*2+5)*n+1 : ℕ) : ℝ) ≤ W*R ∧
    precision ≤ (⌈precision⌉₊:ℝ) ∧ (2:ℝ)^(precision/3) ≤ 2^⌈precision⌉₊ ∧
    (⌈precision⌉₊:ℝ) ≤ (W*R+precision+1)*(u:ℝ)^2 := by
  intro T bits
  have hu₀ : 1 ≤ u := by exact_mod_cast hu
  have hd' := he.trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
  obtain ⟨hsize,ht,hbits⟩ := orbit_size_bits hu₀ (by linarith : 1 ≤ W) hd hd' hwave hu'
  have hT : W ≤ (T:ℝ) := (Nat.le_ceil W).trans (by unfold T; push_cast; linarith)
  exact ⟨ht,hsize,orbit_small hu₀ (le_refl bits) hT hwave he,
    orbit_height hu (by linarith) hn (hbits M P hm hp) hr hprec⟩

end Q484.MovingCompare
