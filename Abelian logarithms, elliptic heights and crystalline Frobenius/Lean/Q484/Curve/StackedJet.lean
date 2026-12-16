import Q484.Curve.CurveConstants

namespace Q484.Curve
open Module
universe u
variable {F ι : Type*} {K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

noncomputable def curveStack {α β γ : Type*} (e : α ≃ β) (f : γ → β → K) :=
  Submodule.span K (Set.range fun b => fun p => f b (e p))

theorem curveStack_le {α β γ : Type*} (e : α ≃ β) (f : γ → β → K)
    (P : Submodule L (β → L)) :
    curveRowExtension e (curveStack e f) ≤ P ↔
      ∀ b, (fun p => algebraMap K L (f b p)) ∈ P := by
  constructor
  · intro h b
    apply h
    let w : curveStack e f :=
      ⟨fun p => f b (e p), Submodule.subset_span ⟨b, rfl⟩⟩
    apply Submodule.subset_span
    exact ⟨w, by funext p; simp [w]⟩
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    change (fun p => algebraMap K L (w (e.symm p))) ∈ P
    unfold curveStack at hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, rfl⟩ := hz
      simpa only [Equiv.apply_symm_apply] using h b
    | zero =>
      simp only [Pi.zero_apply, map_zero]
      exact P.zero_mem
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, map_add]
      exact P.add_mem hx hy
    | smul c x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      exact P.smul_mem (algebraMap K L c) hx

theorem curveStack_jet {α β γ : Type*} (e : α ≃ β) (f g : γ → β → K)
    (u v : L) (hu : u ≠ 0) :
    curveRowExtension e (curveStack e f) ⊔
      Submodule.span L (Set.range fun b => fun p =>
        u * algebraMap K L (g b p) + v * algebraMap K L (f b p)) =
      curveRowExtension e (curveStack e (Sum.elim f g)) := by
  suffices ∀ P : Submodule L (β → L),
      (curveRowExtension e (curveStack e f) ⊔
        Submodule.span L (Set.range fun b => fun p =>
          u * algebraMap K L (g b p) + v * algebraMap K L (f b p)) ≤ P) ↔
      curveRowExtension e (curveStack e (Sum.elim f g)) ≤ P from
    le_antisymm ((this _).mpr le_rfl) ((this _).mp le_rfl)
  intro P
  rw [sup_le_iff, curveStack_le, Submodule.span_le, Set.range_subset_iff, curveStack_le]
  constructor
  · rintro ⟨hf, hg⟩ (b | b)
    · exact hf b
    · have h := P.smul_mem u⁻¹ (P.sub_mem (hg b) (P.smul_mem v (hf b)))
      change (fun p => algebraMap K L (g b p)) ∈ P
      convert h using 1
      funext p
      simp [hu]
  · intro h
    refine ⟨fun b => h (.inl b), fun b => ?_⟩
    exact P.add_mem (P.smul_mem u (h (.inr b))) (P.smul_mem v (h (.inl b)))


/-- The row functions are indexed by copies in the split block. Only
their two coefficient formulas and the block description of V are used. -/
theorem curve_order_of_stacked_rows [Fintype ι] [IsAlgClosed F] [CharZero K]
    {E : Type*} [AddCommGroup E] [Module L E] [CharZero L]
    (V : Submodule L E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (a : ι → ℕ) (P : ∀ j, Submodule L (Fin (a j) → L))
    (r : ι → ℕ) (hr : ∀ j, finrank L (P j) = r j)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (hgraph : ∀ j z, z ∈ P j → ∀ q,
      z (e j (.inr q)) = ∑ t, z (e j (.inl t)) * x ⟨j, t, q⟩)
    (B : ι → Type*) (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (hR : ∀ y ∈ V, ∀ j b, R j b y ∈ P j)
    (A : ∀ j, B j → (Fin (a j) → F) →ₗ[F] K)
    (i : ι) (hi : finrank L (P i) < a i) (b₀ : B i) (hinj : Function.Injective (A i b₀))
    (D : Derivation F K K) (hD : D ≠ 0)
    (t u v : L) (ht : t ≠ 0) (hu : u ≠ 0)
    (h0 : ∀ j b p, R j b (differentialCoeffs c 0) p =
      t * algebraMap K L (A j b (Pi.single p 1)))
    (h1 : ∀ j b p, R j b (differentialCoeffs c 1) p =
      u * algebraMap K L (D (A j b (Pi.single p 1))) +
      v * algebraMap K L (A j b (Pi.single p 1))) :
    (ExactIntegralOrder V c 1 ∨ ExactIntegralOrder V c 2) ∧
      (2 ≤ ∑ j, finrank K (curveStack (e j) (fun b p => A j b (Pi.single p 1))) *
        (a j - r j) → ExactIntegralOrder V c 1) := by
  let f := fun j (b : B j) (p : Fin (a j)) => A j b (Pi.single p 1)
  let g := fun j (b : B j) (p : Fin (a j)) => D (f j b p)
  let W := fun j => curveStack (e j) (f j)
  let S := fun j => curveRowExtension (L := L) (e j) (W j)
  let T := fun j => Submodule.span L (Set.range fun b => fun p =>
    u * algebraMap K L (g j b p) + v * algebraMap K L (f j b p))
  refine curve_incidence_order_of_derivation V c hzero a P S T ?_ ?_ r hr e x hx hk
    hgraph W (fun j => curveStack (e j) (Sum.elim (f j) (g j))) (fun _ => rfl)
    (fun j => curveStack_jet (e j) (f j) (g j) u v hu) i hi (A i b₀) hinj D hD t u v ht hu ?_ ?_
  · intro h j
    apply (curveStack_le (e j) (f j) (P j)).mpr
    intro b
    have he : (fun p => algebraMap K L (f j b p)) =
        t⁻¹ • R j b (differentialCoeffs c 0) := by
      funext p
      simp [h0, f, ht]
    rw [he]
    exact (P j).smul_mem _ (hR _ h j b)
  · intro h j
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    have hm := hR _ h j b
    rw [funext (h1 j b)] at hm
    exact hm
  · exact (S i).smul_mem t (((curveStack_le (e i) (f i) (S i)).mp le_rfl) b₀)
  · exact Submodule.subset_span ⟨b₀, rfl⟩


theorem curve_order_simple_of_stacked_rows [Fintype ι] [IsAlgClosed F] [CharZero K]
    {E : Type*} [AddCommGroup E] [Module L E] [CharZero L]
    (V : Submodule L E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (a : ι → ℕ) (P : ∀ j, Submodule L (Fin (a j) → L))
    (r : ι → ℕ) (hr : ∀ j, finrank L (P j) = r j)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (hgraph : ∀ j z, z ∈ P j → ∀ q,
      z (e j (.inr q)) = ∑ t, z (e j (.inl t)) * x ⟨j, t, q⟩)
    (B : ι → Type*) (R : ∀ j, B j → E →ₗ[L] (Fin (a j) → L))
    (hR : ∀ y ∈ V, ∀ j b, R j b y ∈ P j)
    (A : ∀ j, B j → (Fin (a j) → F) →ₗ[F] K)
    (b₀ : ∀ j, B j) (hinj : ∀ j, Function.Injective (A j (b₀ j)))
    (D : Derivation F K K) (hD : D ≠ 0)
    (t u v : L) (ht : t ≠ 0) (hu : u ≠ 0)
    (h0 : ∀ j b p, R j b (differentialCoeffs c 0) p =
      t * algebraMap K L (A j b (Pi.single p 1)))
    (h1 : ∀ j b p, R j b (differentialCoeffs c 1) p =
      u * algebraMap K L (D (A j b (Pi.single p 1))) +
      v * algebraMap K L (A j b (Pi.single p 1))) 
    (n d m g rank : ℕ) (ha : ∀ j, a j = d * n) (hwidth : ∀ j, r j = m * n)
    (hg : g = Fintype.card ι * n * (d * n))
    (hrank : rank = Fintype.card ι * n * (m * n)) (hgap : rank + 2 ≤ g) :
    ExactIntegralOrder V c 1 := by
  classical
  have hlt : m * n < d * n := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (Fintype.card ι * n) h
    omega
  have hcard : 0 < Fintype.card ι := by
    by_contra! h
    rw [show Fintype.card ι = 0 by omega, zero_mul, zero_mul] at hg
    omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hcard
  have hi : finrank L (P i) < a i := by rw [hr, hwidth, ha]; exact hlt
  apply (curve_order_of_stacked_rows V c hzero a P r hr e x hx hk hgraph B R hR A
    i hi (b₀ i) (hinj i) D hD t u v ht hu h0 h1).2
  let s := fun j => finrank K (curveStack (e j) (fun b p => A j b (Pi.single p 1)))
  have hs : ∀ j, 1 ≤ s j := by
    intro j
    let p : Fin (a j) := ⟨0, by rw [ha]; omega⟩
    let w : curveStack (e j) (fun b p => A j b (Pi.single p 1)) :=
      ⟨fun q => A j (b₀ j) (Pi.single (e j q) 1), Submodule.subset_span ⟨b₀ j, rfl⟩⟩
    have hw : w ≠ 0 := by
      intro hw
      have hz : A j (b₀ j) (Pi.single p 1) = A j (b₀ j) 0 := by
        rw [map_zero]
        have he := congrArg (fun z : curveStack (e j) (fun b p => A j b (Pi.single p 1)) =>
          z.val ((e j).symm p)) hw
        simpa [w] using he
      simpa using congrFun (hinj j hz) p
    letI := nontrivial_of_ne w 0 hw
    exact Module.finrank_pos
  change 2 ≤ ∑ j, s j * (a j - r j)
  simp only [ha, hwidth]
  exact hits_simple_threshold n d m g rank s hg hrank hgap hs

end Q484.Curve

