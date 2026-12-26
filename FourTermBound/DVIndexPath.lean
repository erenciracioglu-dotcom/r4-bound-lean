module

public import FourTermBound.DVAxisExtension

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


variable {j k : ℤ} {t : ℕ}

lemma between (hj : indexRange V i j) (hm : indexRange V i ((j:ℝ)+2*N*((k:ℝ)-j)))
    (ht : t ≤ 2*N) : indexRange V i ((j:ℝ)+t*((k:ℝ)-j)) := by
  have he : (t:ℝ) ≤ 2*N := by exact_mod_cast ht
  rcases le_total (j:ℝ) k with h|h
  · have ha := sub_nonneg.mpr h
    exact ⟨add_nonneg hj.1 (mul_nonneg (by positivity) ha),
      (add_le_add_right (mul_le_mul_of_nonneg_right he ha) _).trans_lt hm.2⟩
  have ha := sub_nonpos.mpr h
  exact ⟨hm.1.trans (add_le_add_right (mul_le_mul_of_nonpos_right he ha) _),
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) ha)).trans_lt hj.2⟩

lemma path_for (hj : indexRange V i j) (hm : Reach (indexRange V i) N j k)
    (ht : t ≤ 2*N) :
    onAxis V i ((value V i j:ℝ)+t*((value V i k:ℝ)-value V i j)) :=
  scaled_index (between hj hm.2 ht)

def Every (V : Progressions n) (i : Fin n) (N : ℕ) (x y : ℝ) :=
  ∀ t : ℕ, t ≤ 2*N → onAxis V i (x+t*(y-x))

lemma two_ways {u v : ℤ} (hu : u ∈ V.axis i) (hv : v ∈ V.axis i)
    (hn : 1 ≤ (N:ℝ)) (hd : 4*(N:ℝ)*|(u:ℝ)-v| ≤ V.len i) :
    ∃ z : ℝ, Every V i N u z ∧ Every V i N v z := by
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
  · exact ⟨value V i k,fun _ ht => path_for h₁ h ht,
      fun _ ht => path_for (k:=k) h₂ (by simp [Reach,h₂]) ht⟩
  exact ⟨value V i j,fun _ ht => path_for (k:=j) h₁ (by simp [Reach,h₁]) ht,
    fun _ ht => path_for h₂ h ht⟩

end DN.Stretch
end FourTerm
