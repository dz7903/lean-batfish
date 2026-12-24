import experiments.fattree.runs.trial.Defs

/-!
# Reading the AS path of a shortest route back from its rendering

The interfaces say, by regexes on the rendering, which AS numbers a shortest path passes. The
solver turns the regex into the decimal strings of the ASes at each position (`ep_strings`,
`e0_strings`); the AS numbers and their tiers follow by computation on those strings.
-/

namespace FatTree.Plain.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-- The aggregation routers of the pods other than 0, the cores, the aggregation routers of
pod 0, by the decimal strings of their AS numbers. -/
def aggrStrs : List String := ["4200001100", "4200001101", "4200001102", "4200001103", "4200001104", "4200001105", "4200002100", "4200002101", "4200002102", "4200002103", "4200002104", "4200002105", "4200003100", "4200003101", "4200003102", "4200003103", "4200003104", "4200003105", "4200004100", "4200004101", "4200004102", "4200004103", "4200004104", "4200004105", "4200005100", "4200005101", "4200005102", "4200005103", "4200005104", "4200005105", "4200006100", "4200006101", "4200006102", "4200006103", "4200006104", "4200006105", "4200007100", "4200007101", "4200007102", "4200007103", "4200007104", "4200007105", "4200008100", "4200008101", "4200008102", "4200008103", "4200008104", "4200008105", "4200009100", "4200009101", "4200009102", "4200009103", "4200009104", "4200009105", "4200010100", "4200010101", "4200010102", "4200010103", "4200010104", "4200010105", "4200011100", "4200011101", "4200011102", "4200011103", "4200011104", "4200011105"]
def coreStrs : List String := ["4200100000", "4200100001", "4200100002", "4200100003", "4200100004", "4200100005", "4200100006", "4200100007", "4200100008", "4200100009", "4200100010", "4200100011", "4200100012", "4200100013", "4200100014", "4200100015", "4200100016", "4200100017", "4200100018", "4200100019", "4200100020", "4200100021", "4200100022", "4200100023", "4200100024", "4200100025", "4200100026", "4200100027", "4200100028", "4200100029", "4200100030", "4200100031", "4200100032", "4200100033", "4200100034", "4200100035"]
def aggr0Strs : List String := ["4200000100", "4200000101", "4200000102", "4200000103", "4200000104", "4200000105"]

set_option crush.backend "cvc5" in
set_option crush.timeout 60 in
theorem ep_strings (t1 t2 t3 t4 : String)
    (hpl : Plain (t1 ++ " " ++ t2 ++ " " ++ t3 ++ " " ++ t4))
    (h : Regex.find reEp (t1 ++ " " ++ t2 ++ " " ++ t3 ++ " " ++ t4) = true) :
    t1 ∈ aggrStrs ∧ t2 ∈ coreStrs ∧ t3 ∈ aggr0Strs ∧ t4 = "4200000200" := by
  simp only [aggrStrs, coreStrs, aggr0Strs, List.mem_cons, List.mem_nil_iff, or_false]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> crush

theorem ep_long (t1 t2 t3 t4 t5 : String)
    (hpl : Plain (t1 ++ " " ++ t2 ++ " " ++ t3 ++ " " ++ t4 ++ " " ++ t5))
    (h : Regex.find reEp (t1 ++ " " ++ t2 ++ " " ++ t3 ++ " " ++ t4 ++ " " ++ t5) = true) :
    False := by
  crush

set_option crush.backend "cvc5" in
set_option crush.timeout 60 in
theorem e0_strings (t1 t2 : String) (hpl : Plain (t1 ++ " " ++ t2))
    (h : Regex.find reE0 (t1 ++ " " ++ t2) = true) :
    t1 ∈ aggr0Strs ∧ t2 = "4200000200" := by
  simp only [aggr0Strs, List.mem_cons, List.mem_nil_iff, or_false]
  refine ⟨?_, ?_⟩ <;> crush

theorem e0_long (t1 t2 t3 : String) (hpl : Plain (t1 ++ " " ++ t2 ++ " " ++ t3))
    (h : Regex.find reE0 (t1 ++ " " ++ t2 ++ " " ++ t3) = true) : False := by
  crush

end FatTree.Plain.K12.Proof
