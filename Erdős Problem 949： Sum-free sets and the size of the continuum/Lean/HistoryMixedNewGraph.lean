import HistoryNewGeometry

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}


structure MixedCollision (X : Frame α) (p : X.coord → ℚ) (j i : X.coord)
    (v : X.coord → ℚ) (a : ℚ) (fixed : X.coord → Prop) : Prop where
  old : v ∈ X.spectrum
  high : X.ht j < X.ht i
  used : p i ≠ 0
  scalar : a ≠ 0
  split : v j = a * p j
  root : v i = 2*a*p i
  missing : ∀ z, p z ≠ 0 → fixed z → v z = 0 → low X.ht X.pair z j i
  extra : ∀ z, p z = 0 → v z ≠ 0 → low X.ht X.pair z j i

def onlySource {ι : Type} (src : ι → σ) (v : ι → ℚ) (j : ι) : Prop :=
  ∀ z, v z ≠ 0 → src z = src j → z = j

theorem no_collision
    {p : X.coord → ℚ} {j i : X.coord} {v : X.coord → ℚ} {a : ℚ}
    {fixed : X.coord → Prop}
    (collision : MixedCollision X p j i v a fixed)
    {src : X.coord → σ} {kind : σ → Option Bool} {xi : σ}
    {edge : X.coord → X.coord → Prop}
    (valid : Valid X edge src (admissibleSources kind xi)) (pclique : clique edge p)
    (marked : p j ≠ 0) (sj : kind (src j) = some true)
    (upper : ∀ z, p z ≠ 0 → X.ht j < X.ht z → kind (src z) = some true)
    (sx : kind xi = some false)
    (anchor : ∃ z, src z = xi ∧ p z ≠ 0 ∧ fixed z)
    (single : ∀ u z, p u ≠ 0 → p z ≠ 0 → src u = src z → u = z)
    (same : ∀ w ∈ X.spectrum, Mixed (kind ∘ src) w → ∀ u z, w u ≠ 0 → w z ≠ 0 →
      src u = src z → X.ht u = X.ht z)
    (ratio : ∀ w ∈ X.spectrum, Mixed (kind ∘ src) w → ∀ z, p z ≠ 0 →
      kind (src z) = some true → w j ≠ 0 → w z ≠ 0 →
      onlySource src w j → onlySource src w z → w j * p z = w z * p j) : False := by
  have pj := collision.used
  have vj : v j ≠ 0 := by rw [collision.split]; exact mul_ne_zero collision.scalar marked
  have vi : v i ≠ 0 := by
    rw [collision.root]
    exact mul_ne_zero (mul_ne_zero (by norm_num) collision.scalar) pj
  have ej := pclique j i marked pj
  obtain ⟨x,hx,px,fx⟩ := anchor
  have vx : v x ≠ 0 := by
    intro he
    have lo := collision.missing x px fx he
    exact (valid.1 x j i (pclique x i px pj) ej lo).2.2.2.1 hx sj
  have mixed : Mixed (kind ∘ src) v :=
    ⟨⟨x,by simp [Function.comp_apply,hx,sx],vx⟩,⟨j,sj,vj⟩⟩
  have uj : onlySource src v j := by
    intro z vz eq
    by_cases pz : p z = 0
    · have lo := collision.extra z pz vz
      exact (valid.1 z j i (valid.2 _ collision.old z i vz vi) ej lo).2.1 eq
    · exact single z j pz marked eq
  have ui : onlySource src v i := by
    intro z vz eq
    by_cases pz : p z = 0
    · have lo := collision.extra z pz vz
      have he := same v collision.old mixed z i vz vi eq
      have hz : z ∈ ({z,j} : Finset X.coord) := by simp
      exact (not_lt_of_ge (he.symm.le.trans (ht_le_rank X.ht X.pair hz)) lo).elim
    · exact single z i pz pj eq
  exact split_contradiction marked pj collision.scalar collision.split collision.root
    (ratio v collision.old mixed i pj (upper i pj collision.high) vj vi uj ui)

#print axioms no_collision
end E949.History
