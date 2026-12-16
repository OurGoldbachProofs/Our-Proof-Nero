import Mathlib

namespace Q484.Geometry

variable {ι P : Type*} [AddCommGroup P]

/-- Coordinate projection on the geometric points of a power. -/
def detectorProjection (i : ι) : (ι → P) →+ P where
  toFun y := y i
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Pointwise construction from the inverse of the addition isogeny
up to multiplication by n. Only its left inverse identity is used.
The coordinate inclusions of K are base-field maps, and these maps
can be pulled back along the first component of the inverse. -/
theorem quasiProjection_of_complement
    (K L : AddSubgroup (ι → P)) (maps : AddSubgroup ((ι → P) →+ P))
    (rowsK : Set (K →+ P))
    (hcoord : ∀ i, (detectorProjection i).comp K.subtype ∈ rowsK)
    (n : ℕ) (hn : 0 < n) (u : (ι → P) →+ (K × L))
    (hinv : ∀ (a : K) (b : L), u ((a : ι → P) + (b : ι → P)) = n • (a, b))
    (hpull : ∀ f ∈ rowsK, f.comp ((AddMonoidHom.fst K L).comp u) ∈ maps) :
    ∃ (m : ℕ) (e : (ι → P) →+ (ι → P)), 0 < m ∧
      (∀ i, (detectorProjection i).comp e ∈ maps) ∧
      (∀ y, e y ∈ K) ∧ (∀ y ∈ K, e y = m • y) := by
  refine ⟨n, K.subtype.comp ((AddMonoidHom.fst K L).comp u), hn,
    fun i => hpull _ (hcoord i), fun y => (u y).1.property, ?_⟩
  intro y hy
  have h := hinv ⟨y, hy⟩ 0
  change u (y + 0) = _ at h
  rw [add_zero] at h
  change K.subtype (u y).1 = n • y
  rw [h]
  change K.subtype (n • (⟨y, hy⟩ : K)) = n • y
  exact map_nsmul K.subtype _ _

/- §11, line 4160. The geometric inputs are the quasi-projection obtained
from the complementary isogeny (Milne, Abelian varieties, Prop. 12.1)
and a multiple of its inverse, and surjectivity of positive multiplication
on geometric points. The additive subgroup of base-field maps must contain
the projections and the coordinate maps of the quasi-projection. -/
theorem detector_of_quasiProjection (K : AddSubgroup (ι → P))
    (maps : AddSubgroup ((ι → P) →+ P))
    (hproj : ∀ i, detectorProjection i ∈ maps)
    (hsurj : ∀ n : ℕ, 0 < n → Function.Surjective (fun x : P => n • x))
    (hsplit : K ≠ ⊤ → ∃ (n : ℕ) (e : (ι → P) →+ (ι → P)), 0 < n ∧
      (∀ i, (detectorProjection i).comp e ∈ maps) ∧
      (∀ y, e y ∈ K) ∧ (∀ y ∈ K, e y = n • y)) :
    K ≠ ⊤ → ∃ f ∈ maps, f ≠ 0 ∧ ∀ y ∈ K, f y = 0 := by
  intro hproper
  obtain ⟨n, e, hn, he, him, hres⟩ := hsplit hproper
  by_contra hnone
  apply hproper
  apply top_unique
  intro y _
  choose x hx using fun i => hsurj n hn (y i)
  have heq : y = e x := by
    funext i
    let f := n • (detectorProjection i : (ι → P) →+ P) -
      (detectorProjection i).comp e
    have hf : f = 0 := by
      by_contra hne
      apply hnone
      refine ⟨f, maps.sub_mem (maps.nsmul_mem (hproj i) n) (he i), hne, ?_⟩
      intro z hz
      change n • z i - e z i = 0
      rw [hres z hz]
      exact sub_self _
    have hz : f x = 0 := by rw [hf]; rfl
    change n • x i - e x i = 0 at hz
    exact (hx i).symm.trans (sub_eq_zero.mp hz)
  rw [heq]
  exact him x

end Q484.Geometry
