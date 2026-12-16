import Q484.Tensor.ProbeNormalSelector
import Q484.Spectral.ImageTarget
import Q484.Spectral.OrdinaryInhabited
import Q484.Spectral.PlacedOrdinary

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical

variable {S : Type} [Fintype S]

theorem probeOrdinaryNontrivial (Q : OrdinarySystem S) : Nontrivial S := by
  obtain ⟨i⟩ := Q.nonempty
  have : Nonempty S := ⟨i⟩
  by_contra hn
  have hs : ∀ j : S, j = i := fun j => by
    by_contra h
    exact hn ⟨j,i,h⟩
  have he : fullDiagonal (Set.univ : Set S) Bool = (fun _ => (1 : ℂ)) := by
    funext x
    unfold fullDiagonal
    refine ite_eq_left ⟨x i (Set.mem_univ _), ?_⟩
    intro j hj
    rw [hs j]
  have h := Q.pullback_le (D := fun j => j ∈ (Set.univ : Set S) → Bool)
    (E := fun _ => Unit) (fun _ _ => ()) (fun _ => (1 : ℂ))
  change Q.value (fun j => j ∈ (Set.univ : Set S) → Bool) (fun _ => (1 : ℂ)) ≤ _ at h
  rw [← he, probe_univ_diagonal_value, Q.unit 1 one_ne_zero] at h
  norm_num at h

theorem probeOrdinarySupply (B : OrdinarySystem Bool) (S : Type) [Fintype S]
    [Nontrivial S] : Nonempty (OrdinarySystem S) := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne S
  refine ⟨B.placedOrdinary (fun i : S => if i = b then true else false) ?_⟩
  rintro (_ | _)
  · exact ⟨a,by simp [hab]⟩
  · exact ⟨b,by simp⟩

variable {T : ImageTarget}

def ProbeTargetNormal (x : S → T.Y) (Q : OrdinarySystem S) (t : ℝ) : Prop :=
  0 ≤ t ∧
    (∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      T.cost S x D V = t * (log (Q.value D V) / log 2)) ∧
    ∀ (I : Type) [Fintype I] (e : I → S) (D : I → Type)
      [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
      T.cost I (x ∘ e) D V = t * (log (Q.placed e D V) / log 2)

theorem probeSingleNormal
    (collapse : ∀ (I : Type) [Fintype I] (y : T.Y)
      (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      V ≠ 0 → T.cost I (fun _ => y) D V = 0)
    (x : S → T.Y) (h : (Set.range x).Subsingleton) (Q : OrdinarySystem S) :
    ProbeTargetNormal (T := T) x Q 0 := by
  obtain ⟨i⟩ := Q.nonempty
  have he : x = fun _ => x i := funext fun j => h ⟨j,rfl⟩ ⟨i,rfl⟩
  refine ⟨le_rfl, ?_, ?_⟩
  · intro D _ V hV
    rw [he, zero_mul]
    exact collapse S (x i) D V hV
  · intro I _ e D _ V hV
    rw [he, zero_mul]
    exact collapse I (x i) D V hV

theorem probeSingleNormalExists
    (collapse : ∀ (I : Type) [Fintype I] (y : T.Y)
      (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      V ≠ 0 → T.cost I (fun _ => y) D V = 0)
    (supply : Nonempty (OrdinarySystem S))
    (x : S → T.Y) (h : (Set.range x).Subsingleton) :
    ∃ Q t, ProbeTargetNormal (T := T) x Q t := by
  obtain ⟨Q⟩ := supply
  exact ⟨Q,0,probeSingleNormal (T := T) collapse x h Q⟩

theorem probeNormalOfNoncollapsed [Nontrivial T.Y]
    (collapse : ∀ (I : Type) [Fintype I] (y : T.Y)
      (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      V ≠ 0 → T.cost I (fun _ => y) D V = 0)
    (regular : ∀ (I : Type) [Fintype I] [Nontrivial I] (x : I → T.Y),
      ¬ (Set.range x).Subsingleton → ∃ Q t, ProbeTargetNormal (T := T) x Q t)
    [Nontrivial S] (x : S → T.Y) : ∃ Q t, ProbeTargetNormal (T := T) x Q t := by
  by_cases h : (Set.range x).Subsingleton
  · obtain ⟨a,b,hab⟩ := exists_pair_ne T.Y
    obtain ⟨B,_,_⟩ := regular Bool (fun i => if i then b else a)
      (fun hs => hab (hs ⟨false,rfl⟩ ⟨true,rfl⟩))
    exact probeSingleNormalExists (T := T) collapse (probeOrdinarySupply B S) x h
  · exact regular S x h

end Q484.Tensor
