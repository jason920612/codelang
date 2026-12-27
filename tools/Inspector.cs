// Optional Windows controls for the Codelang inspector. All operations
// happen on the form thread. Only accepted commits replace a label or angle.
using System;
using System.Drawing;
using System.Drawing.Imaging;
using System.Globalization;
using System.Runtime.InteropServices;
using System.Text;
using System.Windows.Forms;

public sealed class CodelangInspector : Form {
    class Field : TextBox {
        public void Submit() => OnKeyDown(new KeyEventArgs(Keys.Enter));
    }
    sealed class NameField : Field {
        public event Action<bool> Composition;
        public bool Composing { get; private set; }
        protected override void WndProc(ref Message message) {
            if (message.Msg==0x10D) { // WM_IME_STARTCOMPOSITION
                Composing=true;
                Composition?.Invoke(true);
            }
            base.WndProc(ref message);
            if (message.Msg==0x10E) EndComposition(); // WM_IME_ENDCOMPOSITION
        }
        void EndComposition() {
            if (Composing) { Composing=false; Composition?.Invoke(false); }
        }
        protected override void OnLostFocus(EventArgs e) {
            base.OnLostFocus(e);
            EndComposition();
        }
        public void ReplayIme(bool start) {
            var m=Message.Create(Handle,start ? 0x10D : 0x10E,IntPtr.Zero,IntPtr.Zero);
            WndProc(ref m);
        }
    }
    sealed class Viewport : Panel {
        public Bitmap Image { get; private set; }
        public Viewport() {
            DoubleBuffered=true;
            SetStyle(ControlStyles.Selectable,true);
            TabStop=true;
        }
        public void Display(Bitmap bitmap) {
            var previous=Image;
            Image=bitmap;
            previous?.Dispose();
            Invalidate();
        }
        protected override void OnPaint(PaintEventArgs e) {
            base.OnPaint(e);
            if (Image!=null) e.Graphics.DrawImageUnscaled(Image,0,0);
        }
        public void Pointer(int x, bool down) {
            var e=new MouseEventArgs(MouseButtons.Left,1,x,0,0);
            if (down) OnMouseDown(e); else OnMouseMove(e);
        }
    }

    readonly NameField nameField=new NameField();
    readonly Field angleField=new Field();
    readonly ListBox objects=new ListBox();
    readonly Viewport view=new Viewport();
    readonly SplitContainer split=new SplitContainer();
    readonly Label title=new Label(), status=new Label();
    readonly string[] names={ "方塊 A", "方塊 B" };
    readonly UTF8Encoding utf8=new UTF8Encoding(false,true);
    readonly CodelangDesktopEvents model;
    readonly CodelangGpu gpu;
    readonly Form surface=new Form { ShowInTaskbar=false };
    bool refreshing, closed, ready;
    int anchor, initial;
    int Id => (int)model.State[0];
    int Angle => (int)model.State[1+Id];
    long Send(int kind,int value=0) => closed ? -1 : model.Post(kind,Id,value);
    static readonly Color ink=Color.FromArgb(29,43,65);
    static readonly Color paper=Color.FromArgb(244,247,252);

    static Label Caption(string text) {
        return new Label {Text=text, ForeColor=ink, AutoSize=true, Dock=DockStyle.Top,
            Padding=new Padding(0,14,0,6)};
    }
    public CodelangInspector(IntPtr step, IntPtr gpuStep, IntPtr camera) {
        Text="Codelang   /   物件編輯器";
        StartPosition=FormStartPosition.CenterScreen;
        AutoScaleDimensions=new SizeF(96,96);
        AutoScaleMode=AutoScaleMode.Dpi;
        var uiFont=new Font("Microsoft JhengHei UI",11);
        Font=uiFont;
        Disposed+=(s,e)=>uiFont.Dispose();
        ForeColor=ink;
        BackColor=paper;
        ClientSize=new Size(970,570);
        MinimumSize=new Size(780,440);
        MaximumSize=new Size(4096,4096);
        var scene=new Panel {Dock=DockStyle.Left,Width=170,Padding=new Padding(14,8,14,14)};
        objects.Dock=DockStyle.Fill;
        objects.IntegralHeight=false;
        objects.Items.AddRange(names);
        objects.SelectedIndex=0;
        scene.Controls.Add(objects);
        scene.Controls.Add(Caption("場景物件"));
        split.Dock=DockStyle.Fill;
        split.Size=new Size(800,570);
        split.FixedPanel=FixedPanel.Panel2;
        split.SplitterWidth=7;
        split.SplitterDistance=560;
        split.Panel1MinSize=200;
        split.Panel2MinSize=180;
        split.Panel1.BackColor=Color.FromArgb(8,16,29);
        split.Panel2.Padding=new Padding(14,8,16,14);
        view.Dock=DockStyle.Fill;
        view.Cursor=Cursors.SizeWE;
        title.Dock=DockStyle.Top;
        title.Height=48;
        title.UseMnemonic=false;
        title.AutoEllipsis=true;
        title.Padding=new Padding(16,0,0,0);
        title.ForeColor=Color.FromArgb(143,236,220);
        title.TextAlign=ContentAlignment.MiddleLeft;
        status.Dock=DockStyle.Bottom;
        status.Height=55;
        status.TextAlign=ContentAlignment.MiddleLeft;
        split.Panel1.Controls.Add(view);
        split.Panel1.Controls.Add(title);
        split.Panel2.Controls.Add(status);
        nameField.Dock=angleField.Dock=DockStyle.Top;
        nameField.AccessibleName="物件名稱";
        angleField.AccessibleName="水平角度";
        angleField.ImeMode=ImeMode.Disable;
        split.Panel2.Controls.Add(Caption("按 Enter 套用欄位\n拖曳模型可旋轉"));
        split.Panel2.Controls.Add(angleField);
        split.Panel2.Controls.Add(Caption("水平角度  −180 至 180°"));
        split.Panel2.Controls.Add(nameField);
        split.Panel2.Controls.Add(Caption("物件名稱"));
        Controls.Add(split);
        Controls.Add(scene);
        try {
            model=new CodelangDesktopEvents(step,"nextEditorEvent",
                new long[]{1,0,-35,42,utf8.GetByteCount(names[0]),utf8.GetByteCount(names[1]),0});
            gpu=new CodelangGpu(surface.Handle,gpuStep,camera,false);
            Bind();
            ready=true;
            RefreshSelection();
        } catch { Dispose(); throw; }
    }
    void Bind() {
        objects.SelectedIndexChanged+=(s,e)=>{
            if (closed || refreshing || objects.SelectedIndex<0) return;
            view.Capture=false;
            if (model.Post(1,objects.SelectedIndex+1,0)==1) RefreshSelection();
        };
        nameField.Enter+=(s,e)=>Send(2,1);
        angleField.Enter+=(s,e)=>Send(2,2);
        nameField.Leave+=(s,e)=>{ if (!closed) { Send(2); nameField.Text=names[Id-1]; } };
        angleField.Leave+=(s,e)=>{ if (!closed) { Send(2); angleField.Text=Angle.ToString(); } };
        nameField.Composition+=start=>Send(start ? 3 : 4);
        nameField.KeyDown+=(s,e)=>{
            if (e.KeyCode!=Keys.Enter || nameField.Composing || closed) return;
            e.SuppressKeyPress=true;
            CommitName();
        };
        angleField.KeyDown+=(s,e)=>{
            if (e.KeyCode!=Keys.Enter || closed) return;
            e.SuppressKeyPress=true;
            CommitAngle();
        };
        view.Enter+=(s,e)=>Send(2,3);
        view.Leave+=(s,e)=>{ view.Capture=false; Send(2); };
        view.MouseDown+=(s,e)=>{
            if (closed || e.Button!=MouseButtons.Left) return;
            view.Select();
            Send(2,3);
            Send(7);
            if (model.State[1]!=5) return;
            anchor=e.X;
            initial=Angle;
            view.Capture=true;
            if (!view.Capture) Send(8);
        };
        view.MouseMove+=(s,e)=>{
            if (closed || !view.Capture || e.Button!=MouseButtons.Left) return;
            int angle=Math.Clamp(initial+(e.X-anchor)*96/view.DeviceDpi,-180,180);
            if (Send(10,angle)==1) RefreshScene();
        };
        view.MouseUp+=(s,e)=>view.Capture=false;
        view.MouseCaptureChanged+=(s,e)=>{ if (!view.Capture) Send(8); };
        Deactivate+=(s,e)=>view.Capture=false;
        view.Resize+=(s,e)=>DrawScene();
    }
    void Feedback(string text, bool error=false) {
        status.Text=text;
        status.ForeColor=error ? Color.Firebrick : Color.Teal;
    }
    void CommitName() {
        if (closed) return;
        string candidate=nameField.Text.Trim();
        int bytes=0;
        try { bytes=utf8.GetByteCount(candidate); } catch (EncoderFallbackException) {}
        if (Send(5,bytes)!=1) { Feedback("請完成組字並輸入 1 至 96 個 UTF-8 位元組",true); return; }
        names[Id-1]=candidate;
        refreshing=true;
        try { objects.Items[Id-1]=candidate; }
        finally { refreshing=false; }
        nameField.Text=candidate;
        Feedback("已套用名稱");
        RefreshScene();
    }
    void CommitAngle() {
        if (closed) return;
        if (!int.TryParse(angleField.Text,NumberStyles.Integer,CultureInfo.InvariantCulture,out int value)
            || Send(6,value)!=1) {
            Feedback("請輸入 −180 至 180 的整數",true);
            angleField.Text=Angle.ToString();
            return;
        }
        Feedback("已套用角度");
        RefreshScene();
    }
    void RefreshSelection() {
        nameField.Text=names[Id-1];
        Feedback("");
        RefreshScene();
    }
    void RefreshScene() {
        angleField.Text=Angle.ToString();
        title.Text=$"{names[Id-1]}     /     {Angle}°";
        DrawScene();
    }
    void DrawScene() {
        if (!ready || closed) return;
        int w=Math.Min(view.ClientSize.Width,4096);
        int h=Math.Min(view.ClientSize.Height,4096);
        byte[] pixels=gpu.Render(w,h,Angle*Math.PI/180,0.42,true);
        if (pixels.Length==0) return;
        var image=new Bitmap(w,h,PixelFormat.Format32bppArgb);
        try {
            var data=image.LockBits(new Rectangle(0,0,w,h),ImageLockMode.WriteOnly,image.PixelFormat);
            try { Marshal.Copy(pixels,0,data.Scan0,pixels.Length); }
            finally { image.UnlockBits(data); }
            image.RotateFlip(RotateFlipType.RotateNoneFlipY);
        } catch { image.Dispose(); throw; }
        view.Display(image);
    }
    void Shutdown() {
        if (closed) return;
        closed=true;
        try {
            if (model!=null && model.Post(9,0,0)!=-1) throw new InvalidOperationException("Close rejected");
        } finally {
            try { gpu?.Dispose(); }
            finally {
                surface.Dispose();
                model?.Dispose();
                view.Display(null);
            }
        }
    }
    protected override void OnFormClosing(FormClosingEventArgs e) {
        base.OnFormClosing(e);
        if (!e.Cancel) Shutdown();
    }
    protected override void Dispose(bool disposing) {
        if (disposing) Shutdown();
        base.Dispose(disposing);
    }

    static void Expect(bool ok,string label) {
        if (!ok) throw new InvalidOperationException("Inspector check failed: "+label);
    }
    public void Smoke() {
        // Operate the hidden form. No OS keyboard, mouse or IME settings are changed.
        _=Handle; _=objects.Handle; _=nameField.Handle; _=angleField.Handle; _=view.Handle;
        objects.SelectedIndex=1;
        Expect(Id==2 && Angle==42,"selection");
        nameField.Select();
        Expect(model.State[1]==1,"name focus");
        nameField.ReplayIme(true);
        nameField.Text="中";
        nameField.Submit();
        Expect(model.State[1]==4 && names[1]=="方塊 B","composition");
        nameField.Text="中文方塊";
        nameField.ReplayIme(false);
        nameField.Submit();
        Expect(names[1]=="中文方塊" && model.State[5]==12 && title.Text.Contains(names[1]),"name commit");
        angleField.Select();
        Expect(model.State[1]==2,"angle focus");
        angleField.Text="999";
        angleField.Submit();
        Expect(Angle==42 && angleField.Text=="42","invalid number");
        angleField.Text="bad";
        angleField.Submit();
        Expect(Angle==42,"invalid text");
        angleField.Text="-15";
        angleField.Submit();
        Expect(Angle== -15 && title.Text.Contains("-15"),"value commit");
        view.Pointer(2,true);
        Expect(view.Capture && model.State[1]==5,"pointer capture");
        view.Pointer(2+view.DeviceDpi,false);
        Expect(Angle==81,"drag");
        view.Capture=false;
        Expect(model.State[1]==3,"pointer release");
        int width=view.Width;
        split.SplitterDistance-=36;
        Expect(view.Width<width && view.Image.Width==view.Width,"splitter");
        width=view.Width;
        Scale(new SizeF(1.25f,1.25f));
        Expect(view.Width>width && view.Image.Width==view.Width && Angle==81,"125% scale");
        objects.SelectedIndex=0;
        Expect(Angle== -35 && names[0]=="方塊 A","independent objects");
        Close();
        Expect(closed && Send(6,100)==-1 && model.State[0]==0 && model.State[2]== -35,"late edit");
    }
}
