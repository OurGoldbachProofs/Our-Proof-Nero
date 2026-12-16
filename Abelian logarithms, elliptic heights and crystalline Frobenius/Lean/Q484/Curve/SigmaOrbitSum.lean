import Q484.Curve.SigmaTraceIdempotent

namespace Q484.Curve

variable {G E : Type*} [Group G] [Ring E] [Algebra ℚ E]
    (act : G →* (E ≃ₐ[ℚ] E))

theorem sigmaOrbitFixedUnit {D : Type*} [DivisionRing D] [Algebra ℚ D]
    (inc : D →ₐ[ℚ] E) (fixed : ∀ x, (∀ σ, act σ x = x) ↔ x ∈ inc.range) :
    ∀ x : E, x ≠ 0 → (∀ σ, act σ x = x) → IsUnit x := by
  intro x hx h
  obtain ⟨y,rfl⟩ := (fixed x).mp h
  have hy : y ≠ 0 := fun eq => hx (by rw [eq,map_zero])
  exact (isUnit_iff_ne_zero.mpr hy).map inc

theorem sigmaOrbitSum [FiniteDimensional ℚ E]
    (e : E) (he : e * e = e) (hn : e ≠ 0)
    (fin : (Set.range fun σ => act σ e).Finite)
    {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (d : E →+* Module.End F V) (p : V →ₗ[F] W) (hp : p ≠ 0)
    (kill : ∀ σ, p.comp (d (act σ e)) = 0)
    (fixed : ∀ x : E, x ≠ 0 → (∀ σ, act σ x = x) → IsUnit x) : False := by
  classical
  let J := Set.range fun σ => act σ e
  letI : Fintype J := fin.fintype
  letI : Nonempty J := ⟨⟨_,1,rfl⟩⟩
  let move (σ : G) (j : J) : J := ⟨act σ j.val, by
    obtain ⟨τ,hτ⟩ := j.property
    refine ⟨σ * τ, ?_⟩
    change act (σ * τ) e = act σ j.val
    rw [map_mul,← hτ]
    rfl⟩
  have comp (σ τ : G) (j : J) : act σ (act τ j.val) = act (σ * τ) j.val := by
    rw [map_mul]
    rfl
  let perm (σ : G) : Equiv.Perm J :=
    ⟨move σ, move σ⁻¹,
      fun j => Subtype.ext ((comp σ⁻¹ σ j).trans (by rw [inv_mul_cancel,map_one]; rfl)),
      fun j => Subtype.ext ((comp σ σ⁻¹ j).trans (by rw [mul_inv_cancel,map_one]; rfl))⟩
  have idem (j : J) : j.val * j.val = j.val := by
    obtain ⟨σ,hσ⟩ := j.property
    rw [← hσ,← map_mul,he]
  have nz (j : J) : j.val ≠ 0 := by
    obtain ⟨σ,hσ⟩ := j.property
    rw [← hσ]
    exact fun h => hn ((act σ).injective (h.trans (map_zero (act σ)).symm))
  have nonzero := sigmaTraceIdempotentRing (F := ℚ) (fun j : J => j.val) idem nz
  have invariant (σ : G) : act σ (∑ j : J, j.val) = ∑ j : J, j.val := by
    rw [map_sum]
    exact Equiv.sum_comp (perm σ) (fun j : J => j.val)
  refine sigmaTraceNotUnitRing d (fun j : J => j.val) p hp ?_ (fixed _ nonzero invariant)
  intro j x
  obtain ⟨σ,hσ⟩ := j.property
  rw [← hσ]
  exact DFunLike.congr_fun (kill σ) x

end Q484.Curve
