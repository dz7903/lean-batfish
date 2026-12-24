import experiments.fattree.runs.trial.Defs

/-! # AS numbers read off renderings, by the solver -/

namespace FatTree.Plain.K12.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

set_option crush.timeout 100

/-- The AS numbers, in decimal, of the aggregation routers of pod 0, the cores, and the
aggregation routers of the other pods. -/
def a0Strs : List String := ["4200000100", "4200000101", "4200000102", "4200000103", "4200000104", "4200000105"]
def coreStrs : List String := ["4200100000", "4200100001", "4200100002", "4200100003", "4200100004", "4200100005", "4200100006", "4200100007", "4200100008", "4200100009", "4200100010", "4200100011", "4200100012", "4200100013", "4200100014", "4200100015", "4200100016", "4200100017", "4200100018", "4200100019", "4200100020", "4200100021", "4200100022", "4200100023", "4200100024", "4200100025", "4200100026", "4200100027", "4200100028", "4200100029", "4200100030", "4200100031", "4200100032", "4200100033", "4200100034", "4200100035"]
def aggStrs : List String := ["4200001100", "4200001101", "4200001102", "4200001103", "4200001104", "4200001105", "4200002100", "4200002101", "4200002102", "4200002103", "4200002104", "4200002105", "4200003100", "4200003101", "4200003102", "4200003103", "4200003104", "4200003105", "4200004100", "4200004101", "4200004102", "4200004103", "4200004104", "4200004105", "4200005100", "4200005101", "4200005102", "4200005103", "4200005104", "4200005105", "4200006100", "4200006101", "4200006102", "4200006103", "4200006104", "4200006105", "4200007100", "4200007101", "4200007102", "4200007103", "4200007104", "4200007105", "4200008100", "4200008101", "4200008102", "4200008103", "4200008104", "4200008105", "4200009100", "4200009101", "4200009102", "4200009103", "4200009104", "4200009105", "4200010100", "4200010101", "4200010102", "4200010103", "4200010104", "4200010105", "4200011100", "4200011101", "4200011102", "4200011103", "4200011104", "4200011105"]

/-- A rendering found by `re` has no segment written with brackets. -/
def NoBrackets (re : Regex) : Prop :=
  ∀ pre post o : String, (o = "{" ∨ o = "(" ∨ o = "[") → Plain (pre ++ o ++ post) →
    Regex.find re (pre ++ o ++ post) = true → False

set_option crush.backend "cvc5" in
theorem nb_ep : NoBrackets reEp := by
  intro pre post o ho hp h
  rcases ho with rfl | rfl | rfl <;> crush

set_option crush.backend "cvc5" in
theorem nb_e0x : NoBrackets reE0x := by
  intro pre post o ho hp h
  rcases ho with rfl | rfl | rfl <;> crush

set_option crush.backend "z3" in
theorem tok_ep1 (t1 t2 t3 t4 : String) (p1 : Plain t1) (p2 : Plain t2) (p3 : Plain t3)
    (p4 : Plain t4) (h : Regex.find reEp (t1 ++ " " ++ t2 ++ " " ++ t3 ++ " " ++ t4) = true) :
    t1 ∈ aggStrs := by
  simp only [aggStrs, List.mem_cons, List.not_mem_nil, or_false]
  crush

set_option crush.backend "cvc5" in
theorem tok_ep2 (t1 t2 t3 t4 : String) (p1 : Plain t1) (p2 : Plain t2) (p3 : Plain t3)
    (p4 : Plain t4) (h : Regex.find reEp (t1 ++ " " ++ t2 ++ " " ++ t3 ++ " " ++ t4) = true) :
    t2 ∈ coreStrs := by
  simp only [coreStrs, List.mem_cons, List.not_mem_nil, or_false]
  crush

set_option crush.backend "cvc5" in
theorem tok_ep3 (t1 t2 t3 t4 : String) (p1 : Plain t1) (p2 : Plain t2) (p3 : Plain t3)
    (p4 : Plain t4) (h : Regex.find reEp (t1 ++ " " ++ t2 ++ " " ++ t3 ++ " " ++ t4) = true) :
    t3 ∈ a0Strs := by
  simp only [a0Strs, List.mem_cons, List.not_mem_nil, or_false]
  crush

set_option crush.backend "cvc5" in
theorem tok_ep4 (t1 t2 t3 t4 : String) (p1 : Plain t1) (p2 : Plain t2) (p3 : Plain t3)
    (p4 : Plain t4) (h : Regex.find reEp (t1 ++ " " ++ t2 ++ " " ++ t3 ++ " " ++ t4) = true) :
    t4 = "4200000200" := by
  crush

set_option crush.backend "cvc5" in
theorem tok_e0x1 (t1 t2 : String) (p1 : Plain t1) (p2 : Plain t2)
    (h : Regex.find reE0x (t1 ++ " " ++ t2) = true) : t1 ∈ a0Strs := by
  simp only [a0Strs, List.mem_cons, List.not_mem_nil, or_false]
  crush

set_option crush.backend "cvc5" in
theorem tok_e0x2 (t1 t2 : String) (p1 : Plain t1) (p2 : Plain t2)
    (h : Regex.find reE0x (t1 ++ " " ++ t2) = true) : t2 = "4200000200" := by
  crush

end FatTree.Plain.K12.Sol
