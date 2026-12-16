import Q473Plus.Volume.LocalExtension

namespace Q473Plus.Volume.Cartier

variable {A M I J ι : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup M] [Module ℂ M]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    {S : J → Type} [∀ j, CommRing (S j)] [∀ j, Algebra ℂ (S j)]

/-- The source charts I are on the finite normalization. The tests J
are on the smooth resolution and may include exceptional rays. In
particular the restriction spaces need never be replaced by sections
on the resolved pullback of the marked thickening. -/
theorem resolved_survival (m : ℕ)
    (chart : ∀ i, A →ₗ[ℂ] R i) (logChart : ∀ j, M →ₗ[ℂ] S j)
    (x : ι → ∀ i, R i) (center : J → I)
    (pullRing : ∀ j, R (center j) →+* S j)
    (t b : ∀ j, S j) (ray : J → Ray) {ε : ℚ} (hε : 0 ≤ ε) (k : J → ℕ)
    (hk : ∀ j, (k j : ℚ) = m * (ray j).fixedPart ε)
    (hb : ∀ j, t j ^ k j ∣ b j)
    (hmark : ∀ j, (ray j).marked ε → ∃ v, t j ∣ pullRing j (x v (center j)))
    (pull : A →ₗ[ℂ] M)
    (transition : ∀ j s, logChart j (pull s) = b j * pullRing j (chart (center j) s))
    (s : A) (hs : ∀ v, s ∈ globalVanishing chart (x v) m) :
    pull s ∈ globalVanishing logChart t m := by
  apply (Submodule.mem_iInf (fun j => vanishing (logChart j) (t j) m)).mpr
  intro j
  change t j ^ m ∣ logChart j (pull s)
  rw [transition]
  refine local_extension (ray j) hε m (k j) (t j) (b j) _ (hk j) (hb j) ?_
  intro hm
  obtain ⟨v, hv⟩ := hmark j hm
  refine ⟨_, hv, ?_⟩
  have h : x v (center j) ^ m ∣ chart (center j) s :=
    (Submodule.mem_iInf (fun i => vanishing (chart i) (x v i) m)).mp (hs v) (center j)
  rw [← map_pow]
  exact map_dvd (pullRing j) h

end Q473Plus.Volume.Cartier
