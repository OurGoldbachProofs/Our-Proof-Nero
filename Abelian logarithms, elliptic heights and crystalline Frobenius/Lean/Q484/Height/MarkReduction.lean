import Q484.Height.MarkMod
import Q484.Height.TensorCompare
import Q484.Height.MarkPolynomial

namespace Q484.Height
open Q484.Crystal Q484.Readout
noncomputable section
variable {I J : Type} {K : Type*} [Field K]

def rawMarkAction (fst snd : J → I) (e n : K) (u : I → K × K) (c : J → K)
    (w : Col I J → K) : Col I J → K
  | .log i a => w (.log i a) + n * w .scalar * (if a = 0 then (u i).1 else (u i).2)
  | .center j => w (.center j) +
      e * (w (.log (fst j) 0) * (u (snd j)).2 - w (.log (fst j) 1) * (u (snd j)).1)
      + w .scalar * c j
  | a => w a

def markRescale (n : K) (w : Col I J → K) : Col I J → K
  | .log i a => -w (.log i a) / n
  | .center j => -w (.center j) / n
  | a => w a

theorem mark_rescale_action (fst snd : J → I) (e n : K) (hn : n ≠ 0)
    (u : I → K × K) (c : J → K) (w : Col I J → K) :
    markRescale n (rawMarkAction fst snd e n u c w) =
      markFieldAct fst snd e n u c (markRescale n w) := by
  funext a
  cases a <;> simp only [markRescale, rawMarkAction, markFieldAct] <;> field_simp <;> ring

variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem mark_modular_test (fst snd : J → I) (e n : ℤ) (hn : n ≠ 0)
    (k : ℕ) (v : MarkIndex I J → ℤ) (A : Matrix (MarkWord I J k) (MarkWord I J k) ℤ)
    (he : ∀ x, (A.map (Int.castRingHom ℂ)).mulVec x =
      (n:ℂ)^k • tensorAction k (markMatrix fst snd (e:ℂ) (n:ℂ)
        (fun i => ((v (.inl (i,0)) : ℂ), (v (.inl (i,1)) : ℂ)))
        (fun j => (v (.inr j) : ℂ))) x)
    (hnK : (n : K) ≠ 0) {G : Type*}
    (ρ : G → (MarkWord I J k → K) → (MarkWord I J k → K))
    (image : ∀ (u : I → K × K) (c : J → K), ∃ g : G, ∀ x,
      ρ g x = (Matrix.of (fun i j : MarkWord I J k =>
        ∏ t, markFieldMatrix fst snd (e:K) (n:K) u c (i t) (j t))).mulVec x) :
    ∃ (g : G) (s : K), ∀ x, (A.map (Int.castRingHom K)).mulVec x = s • ρ g x := by
  have hB := markFieldMatrix_integer ℂ fst snd e n (by exact_mod_cast hn) v
  rw [markFieldMatrix_complex] at hB
  have hP := markFieldMatrix_integer K fst snd e n hnK v
  obtain ⟨g,hg⟩ := image
    (fun i => ((v (.inl (i,0)) : K), (v (.inl (i,1)) : K)))
    (fun j => (v (.inr j) : K))
  refine ⟨g,(n:K)^k,fun x => ?_⟩
  rw [hg]
  exact tensor_compare k _ A _ n hB he _ hP x

end
end Q484.Height
