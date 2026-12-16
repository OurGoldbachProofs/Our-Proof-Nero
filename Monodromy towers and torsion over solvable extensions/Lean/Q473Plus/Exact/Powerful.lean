import Q473Plus.Exact.PadicWords

namespace Q473Plus.Exact
open Filter Topology Q473Plus.Lie

variable {p : ℕ} [Fact p.Prime] {V S A : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    [TopologicalSpace V] [ContinuousSMul ℤ_[p] V] [TopologicalSpace A] [Zero A] [Finite S]

theorem eventualPowerful
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (cb : Continuous fun x : V × V => b x.1 x.2)
    (D : A → Module.End ℤ_[p] V) (cd : Continuous fun x : A × V => D x.1 x.2)
    (zero : ∀ x, D 0 x = 0)
    (hom : ∀ a x y, b (D a x) (D a y) = D a (D a (b x y)))
    (F : S → Submodule ℤ_[p] V) (compact : ∀ s, IsCompact (F s : Set V))
    (inner : ∀ s, (scaled (p : ℤ_[p]) 12 (F s) : Set V) ∈ 𝓝 (0 : V))
    (u : ℕ → S) (d : ℕ → A) (hd : Tendsto d atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ x ∈ (F (u n)).map (D (d n)), ∀ y ∈ (F (u n)).map (D (d n)),
      b x y ∈ scaled (p : ℤ_[p]) 12 ((F (u n)).map (D (d n))) := by
  have small (s : S) : ∀ᶠ n in atTop, ∀ x ∈ F s, ∀ y ∈ F s,
      D (d n) (b x y) ∈ scaled (p : ℤ_[p]) 12 (F s) := by
    obtain ⟨U,sub,op,h0⟩ := mem_nhds_iff.mp (inner s)
    let inst : CompactSpace (F s) := isCompact_iff_compactSpace.mp (compact s)
    let f := fun z : A × (F s × F s) => D z.1 (b z.2.1.val z.2.2.val)
    have cf : Continuous f :=
      cd.comp (continuous_fst.prodMk (cb.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))
    have cl : IsClosed (Prod.fst '' (f ⁻¹' Uᶜ)) :=
      isClosedMap_fst_of_compactSpace _ (op.isClosed_compl.preimage cf)
    have h : (0 : A) ∈ (Prod.fst '' (f ⁻¹' Uᶜ))ᶜ := by
      rintro ⟨⟨a,x,y⟩,hx,ha⟩
      change a = 0 at ha
      subst a
      exact hx (by simpa only [f,zero] using h0)
    filter_upwards [hd.eventually (cl.isOpen_compl.mem_nhds h)] with n hn
    intro x hx y hy
    apply sub
    by_contra bad
    exact hn ⟨(d n,⟨x,hx⟩,⟨y,hy⟩),bad,rfl⟩
  filter_upwards [eventually_all.mpr small] with n hn
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨z,hz,eq⟩ := hn (u n) x hx y hy
  change (p : ℤ_[p])^12 • z = D (d n) (b x y) at eq
  refine ⟨_,⟨z,hz,rfl⟩,?_⟩
  change (p : ℤ_[p])^12 • D (d n) z = _
  rw [hom,← eq,map_smul]

end Q473Plus.Exact
