import Q484.Signed.CMGlobalMarked
import Q484.Height.BernardiLocalPair

namespace Q484.Signed
open Q484.Height

theorem cm_common_marked {I F K : Type*} [Fintype I] [Field F] [Field K]
    [Algebra F K] [CharZero K] {A ι : I → Type*} [∀ i, AddCommGroup (A i)]
    (v : ∀ i, ι i → A i) (l μ : I → F) (r : I → ℕ)
    (hl : ∀ i, l i ≠ 0) (hr : ∀ i, (r i : F) ≠ 0)
    (h : ∀ i, A i → K) (q : ∀ i, A i →+ K)
    (good : ∀ i, A i → F → Prop) (val : ∀ i, A i → F → K)
    (nt : ∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
      ∀ m : ℕ, 0 < m → m • w ≠ 0)
    (localData : ∀ i, ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ w : A i, m • w ≠ 0 →
      ∃ d, good i (m • w) d ∧ val i (m • w) d =
        (m : K)^2 * ((r i : K)*h i w + algebraMap F K (l i)*algebraMap F K (μ i)*(q i w)^2)) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, 0 < m → n ∣ m →
      ∃ d : ∀ i, A i → F,
        (∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b → good i (m • w) (d i w)) ∧
        ∀ (H : ∀ i, Sym2 (ι i) → K) (Q : (Σ i, ι i) → K) (J : Sym2 (Σ i, ι i) → K),
          (∀ i a, Q ⟨i,a⟩ = algebraMap F K (l i) * q i (v i a)) →
          (∀ i a b, H i s(a,b) = heightPolar (h i) (v i a) (v i b)) →
          (∀ i a b, J s(⟨i,a⟩,⟨i,b⟩) =
            heightPolar (fun w => val i (m • w) (d i w) / (m : K)^2) (v i a) (v i b)) →
          AlgebraicIndependent F (Sum.elim Q J) →
          AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
            Sum.elim (q z.1 ∘ v z.1) (H z.1) z.2) := by
  obtain ⟨n,hn,all⟩ := bernardi_marked_pull v l μ r h q good val nt localData
  refine ⟨n,hn,?_⟩
  intro m hm hd
  obtain ⟨d,j,defj,hgood,pull⟩ := all m hm hd
  refine ⟨d,hgood,?_⟩
  intro H Q J hq hH hJ hi
  refine cm_global_marked_images l μ r hl hr q h j v H Q J hq hH ?_ pull hi
  intro i a b
  rw [show j i = _ from funext (defj i)]
  exact hJ i a b

end Q484.Signed
