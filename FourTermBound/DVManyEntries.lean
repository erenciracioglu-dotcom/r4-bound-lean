module

public import FourTermBound.DVVarySlope

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {i : Fin I.n} {j : Fin m} {L B : ℝ}


variable {E : DI.Sample.Path I.n m → Prop}

lemma many_entries (i : Fin I.n) (j : Fin m) (hp : L < (rule I m U).prob E) :
    ∃ (P : DI.Sample.Path I.n m) (s : Finset ℤ), s ⊆ band (U i) ∧
      L < (s.card:ℝ)/(band (U i)).card ∧ ∀ z ∈ s, E (vary i j P z) := by
  let x := DI.Sample.choices m U ×ˢ I.sites
  have hx : x.Nonempty := ⟨(0,0),mem_product.mpr ⟨stopped m U,I.origin⟩⟩
  let f : DI.Sample.Path I.n m → ℝ := fun P => if E P then 1 else 0
  have hh : (rule I m U).prob E = avg x (fun P => avg (band (U i)) fun z =>
      f (vary i j P z)) := by
    refine (Rule.uniform_apply x hx f).trans ?_
    refine DG.avg_resample ⟨0,by simp [in_band]⟩ (vary i j) (fun P => P.1 i j)
      (fun P h _ hz => vary_mem h hz) ?_ (fun _ _ => vary_back _ _ _ _) (fun _ _ => vary_at _ _ _ _) f
    exact fun P h => directions.mp (mem_product.mp h).1 i j
  rw [hh] at hp
  obtain ⟨P,_,hP⟩ := avg.select hp hx
  refine ⟨P,(band (U i)).filter fun z => E (vary i j P z),filter_subset _ _,?_,
    fun _ h => (mem_filter.mp h).2⟩
  simpa only [avg,f,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using hP

lemma column_linear (P : DI.Sample.Path n m) (i : Fin n) (j : Fin m) (z : ℤ)
    (A : Line n d) (l : Fin d) :
    A (motion (vary i j P z).1 (axis j)) l =
      z*A (axis i) l + A (motion (vary i j P 0).1 (axis j)) l := by
  rw [vary_column,map_add,map_zsmul,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul,add_comm]

end DH
end FourTerm
