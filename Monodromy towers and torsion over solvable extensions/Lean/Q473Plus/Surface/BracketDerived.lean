import Q473Plus.Surface.BracketDepth
import Q473Plus.Exact.ProductWords

namespace Q473Plus.Surface
open Q473Plus.Exact Q473Plus.Lie
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {G I J : Type*} [Group G] [TopologicalSpace G]

theorem surface_log_dense {S : Type*}
    (log : G → Matrix (Fin 4) (Fin 4) ℤ_[p]) (cont : Continuous log)
    (H : Subgroup G) (ι : S → G) (dense : closure (Set.range ι) = (H : Set G)) :
    Submodule.span ℤ_[p] (Set.range (log ∘ ι)) =
      Submodule.span ℤ_[p] (log '' (H : Set G)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact Submodule.subset_span ⟨ι x,dense ▸
      (subset_closure (Set.mem_range_self x) : ι x ∈ closure (Set.range ι)),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    let T := Submodule.span ℤ_[p] (Set.range (log ∘ ι))
    have fg : T.FG := IsNoetherian.noetherian _
    have sub := closure_minimal
      (show Set.range ι ⊆ log ⁻¹' (T : Set (Matrix (Fin 4) (Fin 4) ℤ_[p])) by
        rintro _ ⟨g,rfl⟩
        exact Submodule.subset_span ⟨g,rfl⟩)
      ((Submodule.isCompact_of_fg fg).isClosed.preimage cont)
    rw [dense] at sub
    exact sub hx

theorem surface_jacobi {R : Type*} [CommRing R] (x y z : Matrix (Fin 4) (Fin 4) R) :
    matBracket R x (matBracket R y z) =
      matBracket R (matBracket R x y) z + matBracket R y (matBracket R x z) := by
  simp only [matBracket_apply,mul_sub,sub_mul,mul_assoc]
  abel

noncomputable def surfaceLayer (p : ℕ) [Fact p.Prime] (D c : ℤ_[p])
    (L r : ℕ) (a b : ℕ → ℤ_[p]) (h : ℕ) :=
  scaledF D ((p : ℤ_[p])^L) c (a h) (b h) (p : ℤ_[p]) (r*2^h)

theorem surface_derived [IsTopologicalGroup G]
    (D c : ℤ_[p]) (L r : ℕ) (a b : ℕ → ℤ_[p])
    (h₂ : IsUnit (2 : ℤ_[p])) (hc : c ∣ (p : ℤ_[p])^L)
    (hn : a 0 ^ 2-D*b 0 ^ 2 = 1)
    (ha : ∀ n, IsUnit (a n)) (hb : ∃ e : ℤ_[p], IsUnit e ∧ b 0 = c*e)
    (re : ∀ n, a (n+1) = a n ^ 2+D*b n ^ 2)
    (im : ∀ n, b (n+1) = 2*a n*b n) (hr : 2*L+12 ≤ r)
    (log : G → Matrix (Fin 4) (Fin 4) ℤ_[p])
    (cont : Continuous log) (one : log 1 = 0) (inv : ∀ x, log x⁻¹ = -log x)
    (H : ℕ → Subgroup G)
    (step : ∀ h, H (h+1) = (⁅H h,H h⁆ : Subgroup G).topologicalClosure)
    (base : Submodule.span ℤ_[p] (log '' (H 0 : Set G)) = surfaceLayer p D c L r a b 0)
    (prod : ∀ h x y, log x ∈ surfaceLayer p D c L r a b (h+1) →
      log y ∈ surfaceLayer p D c L r a b (h+1) →
      ∃ (t : Matrix (Fin 4) (Fin 4) ℤ_[p]) (f : I → Matrix (Fin 4) (Fin 4) ℤ_[p]),
        (2 : ℤ_[p]) • t = matBracket ℤ_[p] (log x) (log y) ∧
        HasSum f (log (x*y) - (log x + log y) - t) ∧
        ∀ i, higherWord (matBracket ℤ_[p]) p (surfaceLayer p D c L r a b h) 0 (f i))
    (comm : ∀ h, ∀ x ∈ H h, ∀ y ∈ H h, ∃ f : J → Matrix (Fin 4) (Fin 4) ℤ_[p],
      HasSum f (log ⁅x,y⁆ - matBracket ℤ_[p] (log x) (log y)) ∧
      ∀ j, higherWord (matBracket ℤ_[p]) p (surfaceLayer p D c L r a b h) 0 (f j))
    (h : ℕ) :
    Submodule.span ℤ_[p] (log '' (H h : Set G)) = surfaceLayer p D c L r a b h := by
  induction h with
  | zero => exact base
  | succ h ih =>
    have ht : c ∣ ((p : ℤ_[p])^L)^2 := by rw [sq]; exact dvd_mul_of_dvd_left hc _
    have eq : layer (matBracket ℤ_[p]) (surfaceLayer p D c L r a b h) 1 =
        surfaceLayer p D c L r a b (h+1) := by
      unfold surfaceLayer
      rw [← scaled_surface_layers D _ c _ r a b h₂ ht hn ha hb re im h]
      exact scaled_surface_layers D _ c _ r a b h₂ ht hn ha hb re im (h+1)
    have depth : 2*L+12 ≤ r*2^h := hr.trans (Nat.le_mul_of_pos_right r (by positivity))
    have div (n : ℕ) : c ∣ b n := by
      induction n with
      | zero => obtain ⟨e,_,he⟩ := hb; exact ⟨e,he⟩
      | succ n ih' => rw [im]; exact dvd_mul_of_dvd_right ih' _
    have power : ∀ x ∈ surfaceLayer p D c L r a b h, ∀ y ∈ surfaceLayer p D c L r a b h,
        matBracket ℤ_[p] x y ∈ scaled (p : ℤ_[p]) 12 (surfaceLayer p D c L r a b h) := by
      intro x hx y hy
      exact scaled_surface_depth D c (a h) (b h) (p : ℤ_[p]) L (r*2^h) 12 hc (div h) depth
        (Submodule.subset_span ⟨x,hx,y,hy,rfl⟩)
    have fg : (surfaceLayer p D c L r a b h).FG := IsNoetherian.noetherian _
    rw [step,← eq]
    refine padicDerivedFromWords _ _ surface_jacobi power log (H h) fg ih cont one inv ?_ (comm h)
    intro x y hx hy
    obtain ⟨t,f,half,sum,words⟩ := prod h x y (eq ▸ hx) (eq ▸ hy)
    exact productWords _ _ fg surface_jacobi power _ _ _ t hx hy half f sum words

end Q473Plus.Surface
