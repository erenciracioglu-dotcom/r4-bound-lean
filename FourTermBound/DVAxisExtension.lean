module

public import FourTermBound.DVLongLines
public import FourTermBound.DVDISlice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid CX
namespace DN.Stretch
variable {n m : ℕ} {E L : ℝ}



variable {x y a b : ℝ} {S : ℝ → Prop}


variable {N : ℕ} {V : Progressions n} {i : Fin n}

def indexRange (V : Progressions n) (i : Fin n) (t : ℝ) := 0 ≤ t ∧ t < V.len i

def onAxis (V : Progressions n) (i : Fin n) (t : ℝ) := ∃ z ∈ V.axis i, (z:ℝ) = t

def onProduct (V : Progressions n) (v : Vec n) := ∃ z ∈ V.support, asReal z = v

def value (V : Progressions n) (i : Fin n) (j : ℤ) := V.base i + (V.step:ℤ)*j

lemma scaled_index {j k : ℤ} (h : indexRange V i ((j:ℝ)+N*((k:ℝ)-j))) :
    onAxis V i ((value V i j:ℝ)+N*((value V i k:ℝ)-value V i j)) := by
  let t := j + (N:ℤ)*(k-j)
  have ht : (t:ℝ) = (j:ℝ)+N*((k:ℝ)-j) := by unfold t;push_cast;rfl
  rw [← ht] at h
  have hm : t ∈ Ico (0:ℤ) (V.len i:ℤ) :=
    mem_Ico.mpr ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩
  refine ⟨value V i t,mem_image.mpr ⟨t,hm,rfl⟩,?_⟩
  unfold value t
  push_cast
  ring

lemma extend_index {j k : ℤ} (h : Reach (indexRange V i) N j k) :
    Reach (onAxis V i) N (value V i j) (value V i k) := by
  refine ⟨scaled_index h.1,?_⟩
  have hh : ((2*N:ℕ):ℝ) = 2*(N:ℝ) := by push_cast;rfl
  rw [← hh]
  apply scaled_index
  rw [hh]
  exact h.2

lemma axis_choice {u v : ℤ} (hu : u ∈ V.axis i) (hv : v ∈ V.axis i)
    (hn : 1 ≤ (N:ℝ)) (hd : 4*(N:ℝ)*|(u:ℝ)-v| ≤ V.len i) :
    Choices (onAxis V i) N u v := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  have ht : 4*(N:ℝ)*|(j:ℝ)-k| ≤ (V.len i:ℝ)-0 := by
    push_cast at hd
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hd
    have he : 1 ≤ (V.step:ℝ) := by exact_mod_cast V.positive
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) he)
      (by positivity)).trans hd
  have h₁ : indexRange V i j :=
    ⟨by exact_mod_cast (mem_Ico.mp hj).1,by exact_mod_cast (mem_Ico.mp hj).2⟩
  have h₂ : indexRange V i k :=
    ⟨by exact_mod_cast (mem_Ico.mp hk).1,by exact_mod_cast (mem_Ico.mp hk).2⟩
  rcases pick hn (fun _ a b => ⟨a,b⟩) h₁ ⟨h₁.1,h₁.2.le⟩ ⟨h₂.1,h₂.2.le⟩ ht with h|h
  · exact Or.inl (extend_index h)
  exact Or.inr (extend_index h)

end DN.Stretch
end FourTerm
